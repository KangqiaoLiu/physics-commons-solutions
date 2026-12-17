# Equilibrium Gibbs and boundary continuity estimates

Here \(\chi_T\) is the normalized cosine transform of the boundary momentum autocorrelation. It is not the bulk conductivity.

## Bond marginal domination
In a finite open chain the position energy is k ∑ q_j²/2 + ∑ V(q_{j+1}−q_j), with V(r)=r²/2+r⁴/4. At any bond remove its term V(r), then integrate the remaining Gibbs density over affine fibers with fixed r. The resulting factor g(r) is even by inversion and log-concave by Prékopa's marginal theorem, since the remaining energy is convex. The pinning guarantees the Gaussian majorant used to integrate the fibers. The original bond law has density proportional to e^{-V(r)/T}g(r). Because g is nonincreasing on [0,∞), the law of |r| is stochastically dominated by the absolute value of the isolated bond drawn from e^{-V(r)/T} dr. Indeed, the covariance between g and any increasing test function of |r| is nonpositive under the isolated-bond law, as is seen by subtracting independent copies.


## Continuity of local dynamics and correlations
Replace q and p by q/√T and p/√T for T>0. The normalized position Gibbs energy now contains the same pinning and bond potential V_T(r)=r²/2+T r⁴/4; normalized momenta are standard Gaussians. The dynamics uses V_T and unchanged flip rate. Define the same model at T=0 (harmonic). The symmetric transfer kernel
\[
 K_T(x,y)=\exp[ -k(x^2+y^2)/4 -V_T(y-x)]
\]
and its principal eigenvector and eigenvalue are continuous in the Hilbert–Schmidt topology and the corresponding L² and scalar norms. The kernel statement is dominated convergence; the eigenvector/eigenvalue statement follows from the isolated simple positive eigenvalue with the positive L²-normalization. For the first m sites the joint distribution is proportional to b(x_0)∏K_T(x_j,x_{j+1}) times that eigenvector at the last site, b(x)=e^{-kx²/4}. These densities are continuous in L¹: for a change of the last factor use Cauchy–Schwarz and the bounded operator norms; for a change in one kernel use the absolute kernel difference and its Hilbert–Schmidt norm. This also controls normalization, since the limiting positive density has nonzero integral.

The spectral gap ratio of the transfer operator is uniformly less than 1 on every compact T interval in [0,∞) by positivity and continuity. The fixed-time truncation argument of BOUNDARY_RESPONSE.md is likewise uniform there: position moments are controlled by pinning, force moments by the polynomial potential with bounded coefficients, and cutoff dynamics by the same factorial tail. In a fixed truncation, couple initial positions by total variation, momenta identically and use the same finitely many Poisson flips. Between flips the finite-dimensional ODE depends continuously on T; on bounded horizon the total energy and pinning control escape uniformly for each fixed initial condition and parameter compact interval. Uniform moment bounds give convergence of momentum correlations. Hence the half-line normalized boundary correlation is continuous at each fixed time. Bound (5) applies directly to the normalized model with constants independent of T. Integrate against the bounded drive phase autocorrelation to conclude continuity of W, including the harmonic limit at T=0.

**Sources.** J. Darshan et al., arXiv:2507.11319v2, §2 and Appendix A, https://arxiv.org/html/2507.11319v2. The log-concave marginal and variance arguments use the classical Prékopa and Brascamp–Lieb inequalities (Brascamp and Lieb, J. Funct. Anal. 22 (1976), 366–389).
