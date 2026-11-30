# Finite-field projective-degree probes. A random affine i-plane parametrizes
# the source hyperplane slice. The target equations are random linear forms
# in the original graph coordinates. Report affine intersection LENGTH only.
using Nemo
import Groebner
using Random

const prime = 65521

function sample_graph(kind, count, s, i, seed)
    rng = MersenneTwister(seed)
    K = Nemo.GF(prime)
    R, v = polynomial_ring(K, ["u$j" for j in 1:i]; internal_ordering=:degrevlex)
    m = kind == :pccd ? 2 * count : count
    random_form(terms) = sum((K(rand(rng, 1:prime-1)) * t for t in terms); init=zero(R))
    z = [random_form([one(R); v]) for _ in 1:m]
    if kind == :pccd
        q = [z[a] * z[count+b] + z[b] * z[count+a] for a in 1:count for b in a+1:count]
    else
        monomials = [z[a] * z[b] for a in 1:m for b in a:m]
        q = [random_form(monomials) for _ in 1:s]
    end
    eq = [random_form([one(R); z; q]) for _ in 1:i]
    gb = Groebner.groebner(eq)
    return length(Groebner.quotient_basis(gb))
end

function main()
    for (kind, count, s) in [(:quadrics, 4, 2), (:quadrics, 5, 3), (:pccd, 2, 1),
                             (:pccd, 3, 3), (:pccd, 4, 6)]
        m = kind == :pccd ? 2 * count : count
        values = [1; [sample_graph(kind, count, s, i, 260211+i) for i in 1:m]]
        println("kind=$kind count=$count source_dim=$m quadrics=$s degrees=$values sum=$(sum(values))")
        flush(stdout)
        if kind == :quadrics
            @assert values == [2^min(i, s) for i in 0:m]
        end
    end
end

main()
