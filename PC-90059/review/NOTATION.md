# Notation for the PC-90059 construction

The construction uses the general physical parameters of the challenge. These symbols refer to the normalized system unless marked as physical.

| Symbol | Meaning |
|---|---|
| \(i\) | Pendulum label in \(\mathbb Z/7\mathbb Z\). |
| \(A\), \(b\) | Common amplitude scale and normalized escapement threshold. The physical push torque has magnitude \(A\), and the physical threshold is \(Ab\). |
| \(x=(y,v,z,w)\) | State in the certificate's coordinate order: seven angles, seven angular velocities, then beam coordinate and velocity. Physical coordinates are \((Ay,Av,Az/32,Aw/32)\) in this order. |
| \(\sigma_i\), \(r_i\), \(a\) | Escapement sign, normalized torque residual and normalized beam acceleration. |
| \(S\) | Signed cyclic permutation including beam sign reversal. |
| \(L\), \(U(t)\), \(e\) | Homogeneous affine-limit generator, its exponential, and the unit displacement of angle 0. |
| \(P,s\) | Trial push duration and total duration of the two successive flights in the limiting model. |
| \(F,G(s)\) | Push and coast linear propagators for those trial durations. |
| \(X,Y,V\) | Start, switch and end states of one pair of flights in the limiting model. |
| \(T,h\) | Rational center and half-width of the shooting bracket for \(s\). |
| \(N(s),K\) | Linear part of the closure equation and a rational approximate inverse. |
| \(H\) | Quadratic energy of a homogeneous solution. |
| \(\ell_j,f_j,Q_j\) | Angle covector, incoming vector field and moving-endpoint derivative correction at the hit of pendulum \(j=0,3\). |
| \(R_A,B\) | Recentered nonlinear return map and its derivative at the limiting fixed point. |
| \(d_A,\mathcal T\) | Duration of one pair on the physical orbit and primitive period \(14d_A\). |
| \(D,\eta\) | Denominator of the rational certificate and allowed local absolute residual. A hat denotes a rational approximation. |
| \(\|\,\cdot\,\|\) | Supremum norm of a vector or the induced maximum absolute row-sum norm of a matrix. |
| \(x_*,y_*,v_*\) | Trial columns at one shooting test, corresponding to \(X,Y,V\). |
| \(d_f,u_j\) | Field error bound and trial normalized field at a moving endpoint. |
| \(\kappa,\rho,\lambda\) | Contraction factor over 256 returns, factor per return and physical decay rate. |
| \(T_0,T_1\) | Upper bounds on the initial remainder and on subsequent pair durations. |
| \(p_0,\theta,r\) | Initial physical state, initial reference phase and comparison phase on the orbit. |
