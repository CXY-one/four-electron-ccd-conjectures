# julia --startup-file=no verify_hc.jl
using HomotopyContinuation
using Groebner
using DynamicPolynomials
import Nemo
using LinearAlgebra

const cases = [
    (2, [7,-5,7,3], [-3,4,-4,-1], 4,2),
    (4, [-5,1,6,0], [4,1,-2,2], 0,0),
    (6, [6,6,-1,7], [-4,-3,-1,3], -4,0),
    (8, [5,-2,4,-5], [-4,3,-2,-4], 0,-4),
]

function residuals(x, d, b, o, v)
    q = x[1]*x[4] + x[2]*x[3]
    e = sum(b .* x)
    A = [d[1] v o 0; v d[2] 0 o; o 0 d[3] v; 0 o v d[4]]
    return [b[j] + sum(A[j,k]*x[k] for k=1:4) + reverse(b)[j]*q - e*x[j] for j=1:4]
end

HomotopyContinuation.@var t[1:4]
DynamicPolynomials.@polyvar u[1:4]
for (nreal, d, b, o, v) in cases
    F = HomotopyContinuation.System(residuals(t,d,b,o,v))
    S = HomotopyContinuation.solve(F; start_system=:total_degree, seed=UInt32(4200+nreal), show_progress=false)
    certs = certify(F, S; show_progress=false)
    println("case=",nreal, " finite_nonsingular=",nsolutions(S)," distinct_certified=",ndistinct_certified(certs)," real_certified=",ndistinct_real_certified(certs)," nonreal_certified=",ndistinct_complex_certified(certs)); flush(stdout)
    @assert ndistinct_certified(certs)==8
    @assert ndistinct_real_certified(certs)==nreal
    polys = residuals(u,d,b,o,v) .* (big(1)//big(1))
    gb = Groebner.groebner(polys;ordering=Groebner.DegRevLex(u...))
    println("rational_groebner_length=",length(gb)," degrees=",DynamicPolynomials.maxdegree.(gb)); flush(stdout)
    R, E = Nemo.polynomial_ring(Nemo.QQ,"E")
    M = [0 b[1] b[2] b[3] b[4]; b[1] d[1] v o 0; b[2] v d[2] 0 o; b[3] o 0 d[3] v; b[4] 0 o v d[4]]
    K = Nemo.matrix(R, [R((i==j ? E : 0) - M[i,j]) for i=1:5,j=1:5])
    p = Nemo.det(K)
    function replace_column(j)
        T = deepcopy(K)
        for i=1:5
            T[i,j] = R(i==1 ? 0 : b[6-i])
        end
        return Nemo.det(T)
    end
    Y = replace_column.(1:5)
    f = Y[1]*p - Y[2]*Y[5] - Y[3]*Y[4]
    @assert Nemo.degree(f)==8 && Nemo.degree(Nemo.gcd(f,Nemo.derivative(f)))==0
    @assert Nemo.degree(Nemo.gcd(f,Y[1]))==0 && Nemo.degree(Nemo.gcd(f,p))==0
    println("Nemo exact degree=",Nemo.degree(f)," discriminant_sign=",sign(Nemo.discriminant(f))," gcd(det,f)=gcd(chart,f)=1")
end

