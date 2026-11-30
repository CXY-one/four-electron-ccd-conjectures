"""Reproduce the CCD certificates, numerical cross-checks and Lean axiom audit."""
import argparse
from importlib import metadata
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / 'logs'


def run(label, args, cwd=ROOT):
    print(f'[{label}]', flush=True)
    LOGS.mkdir(exist_ok=True)
    path = LOGS / f'{label}.log'
    with path.open('w', encoding='utf-8') as stream:
        proc = subprocess.Popen(list(map(str, args)), cwd=cwd, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding='utf-8', errors='replace',
                                env=dict(os.environ, PYTHONIOENCODING='utf-8'))
        for line in proc.stdout:
            stream.write(line)
            stream.flush()
            print(line, end='', flush=True)
        if proc.wait():
            raise SystemExit(f'{label} failed. See {path}')


def tool(name):
    exe = os.environ.get(name.upper()) or shutil.which(name)
    if not exe:
        raise SystemExit(f'Install {name}, add it to PATH, or set {name.upper()} to its executable.')
    return exe


def python_runtime():
    versions = [tuple(line.split('==')) for line in (ROOT/'requirements.txt').read_text().splitlines()
                if line and not line.startswith('#')]
    try:
        if all(metadata.version(package)==version for package,version in versions):
            print('Using installed, version-matched Python dependencies.', flush=True)
            return sys.executable
    except metadata.PackageNotFoundError:
        pass
    directory = ROOT / '.venv'
    exe = directory / ('Scripts/python.exe' if os.name == 'nt' else 'bin/python')
    if not exe.exists():
        run('python-environment', [sys.executable, '-m', 'venv', directory])
    run('python-dependencies', [exe, '-m', 'pip', 'install', '--disable-pip-version-check', '-r', ROOT/'requirements.txt'])
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', choices=('all','python','julia','lean'), default='all')
    parser.add_argument('--extended', action='store_true', help='also enumerate degree 2 and 3 for G(3,10) over Q and F32003')
    args = parser.parse_args()
    if args.only in ('all','python'):
        exe = python_runtime()
        scripts = [('eleven-orbits','track_b/flattenings.py'),('twelve-orbits','n12/nilpotent/nilpotent_ranks.py'),
                   ('twelve-parameters','n12/mixed/certify_mixed.py'),('twelve-normality','n12/hyperplane_point.py'),
                   ('pair-roots','track_a/exact_certificates.py'),('pair-fold','track_a/fold_boundary.py')]
        for label,script in scripts:
            run(label,[exe,ROOT/script])
        if args.extended:
            for characteristic in ('32003','0'):
                run('graded310-'+characteristic,[exe,ROOT/'track_c/graded_probe.py','--n','10','--degree','3','--p',characteristic])
    if args.only in ('all','julia'):
        prefix = [tool('julia'), '--startup-file=no', f'--project={ROOT/"julia"}']
        run('julia-dependencies',prefix+['-e','using Pkg; @assert VERSION == v"1.11.9"; Pkg.instantiate()'])
        run('pair-certified',prefix+[ROOT/'track_a/verify_hc.jl'])
        run('graph-slices',prefix+[ROOT/'track_b/slices.jl'])
        for characteristic in ('32003','0'):
            run('example13-'+characteristic,prefix+[ROOT/'track_c/probe_example13.jl',characteristic])
    if args.only in ('all','lean'):
        lake = tool('lake')
        # A developer may already have configured Lake's local dependency overrides.
        if not (ROOT/'lean/.lake/package-overrides.json').exists():
            run('mathlib-cache',[lake,'exe','cache','get'],ROOT/'lean')
        # Independent rank modules are deliberately built one at a time. Each proof
        # checks large exact matrix identities; simultaneous elaboration costs RAM.
        for module in ['OrbitRanks', 'OrbitBridge', 'N12Cartan',
                       *(f'NilpotentTwelveBlock{i}' for i in range(1,7))]:
            run('lean-'+module,[lake,'--wfail','build',module],ROOT/'lean')
        run('lean-build',[lake,'--wfail','build'],ROOT/'lean')
        run('axioms',[sys.executable,ROOT/'main/audit_build.py'])


if __name__ == '__main__':
    main()
