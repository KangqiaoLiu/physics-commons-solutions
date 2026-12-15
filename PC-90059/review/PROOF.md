# A stable seven-cluster motion on a common beam

Seven identical pendula can take turns receiving escapement pushes, with the direction of the push reversing at every turn. In the example below one pendulum finishes its push before the next begins, so each push onset identifies a single label and direction. After seven turns every pendulum has been pushed once and the entire state is reversed. The next seven turns complete the period. This gives seven distinct histories, and a population of seven cannot be partitioned into antiphase pairs.

We establish stability by following the two moving events that connect one onset to the next. In a small-amplitude limit the beam remains coupled to all seven pendula. The resulting linear equations between events permit a rigorous bound on the derivative of this return map. A strict contraction of an iterate persists at positive amplitude, where the motion satisfies the nonlinear equations with their original escapement rules.

## 1. Mechanical system and event sequence

Take unit pendulum mass, length and gravity. Choose beam mass \(25\), pendulum damping \(3/5\), beam damping \(32\) and beam stiffness \(1120\). Let \(A>0\) be the torque magnitude and \(Ab\) the escapement angle, where \(b>0\) will be fixed below. Write the physical angles and angular velocities as \(Ay_i,Av_i\) and the beam displacement and velocity as \(Az/32,Aw/32\). The labels are taken modulo seven. With \(\sigma_i\) equal to \(+1\) or \(-1\) during the corresponding push and zero while waiting, put
\[
 r_i=\sigma_i-\tfrac35v_i-\frac{\sin(Ay_i)}A,\qquad
 a=\frac{-w-35z-\sum_i r_i\cos(Ay_i)+A\sum_i v_i^2\sin(Ay_i)}
 {1-\frac1{32}\sum_i\cos^2(Ay_i)}.
\]
Direct substitution gives
\[
 \dot y_i=v_i,\qquad \dot v_i=r_i-\tfrac1{32}a\cos(Ay_i),
 \qquad \dot z=w,\qquad \dot w=a .
\]
The denominator is at least \(25/32\). The quotient in \(r_i\) extends smoothly to \(y_i\) at \(A=0\), as follows either by its power series or by integrating \(y_i\cos(uAy_i)\) over \(0\le u\le1\).

Let \(S\) act on angles by \((Sy)_i=-y_{i+4}\), similarly on velocities, and by sign reversal on the two beam variables. The controller signs are reversed in the same permutation. Both the vector fields and the switching rules commute with this action. In particular \(S^7\) reverses all signs, \(S^{14}=I\), and \(S^{-1}\) uses \(i+3\) instead of \(i+4\).

At time zero pendulum 0 begins a positive push at \(y_0=0\). Pendula 1, 2 and 3 await a negative push and 4, 5 and 6 await a positive push. When \(y_0\) reaches \(b\) from below, pendulum 0 starts waiting for a negative push. The entire ensemble coasts until pendulum 3 reaches zero from above and starts a negative push. The controllers then agree with the image under \(S\) of the initial controllers. Our first task is to close the mechanical state in these same coordinates and verify that no intervening events occur.

## 2. An exact relative orbit in the affine limit

At \(A=0\), let \(L\) denote the generator with all pendula coasting, \(U(t)=\exp(tL)\) its propagator and \(e\) the unit vector at angle 0. The driven field during the first flight is \(L(x-e)\) for \(x=(y,v,z,w)\). For the purpose of locating the orbit, choose the push duration \(P=1/5\), write \(s\) for the total duration, and define
\[
 F=U(P),\qquad G(s)=U(s-P),\qquad
 Y(x)=F(x-e)+e,\qquad V(x,s)=G(s)Y(x).
\]
We seek \(X,s\) with \(SX=V(X,s)\) and \(X_{y_0}=0\). Closure then forces \(V_{y_3}=0\). We choose \(b=Y(X)_{y_0}\) only after establishing closure. Section 3 shows that these prescribed durations indeed give the first two hits.

The following bounds use the vector supremum norm and the induced maximum absolute row-sum norm. Set
\[
 T=\frac{48024190253336862647929246825}{10^{29}},\qquad
 h=10^{-28},\qquad s\in[T-h,T+h].
\]
Here and below a hat denotes a rational trial quantity. The integer certificates in the Lean source can also be evaluated directly by running
~~~text
python verify_certificate.py submission/Solution.lean
~~~
from a directory containing the script and the submission directory, with standard Python and assertions enabled. We give the error arguments so that the roles of all the finite inequalities are explicit.

Each entry of the certificate is a signed integer divided by \(D=10^{60}\). To read column \(j=0,\ldots,15\) of a packed row \(m\), extract digit \(j\), least significant first, in base \(10^{70}\), then subtract \(10^{65}\). The two seven-dimensional coordinate blocks use the order \(0,\ldots,6\); the final two coordinates are \(z,w\). For an equivariant matrix the remaining rows follow by cyclically rotating each seven-dimensional column block together with the row label. The script checks the generator on all unit vectors and recomputes every matrix entry, including the rotated rows.

Each supplied matrix product has a checked residual of at most \(\eta=10^{-54}\) in operator norm. The same tolerance applies to matrix-vector products in vector norm. For matrices \(J_1,J_2\) with respective error bounds \(d_1,d_2\), an error bound on the stored product is
\[
 \|\widehat J_1\|d_2+d_1(\|\widehat J_2\|+d_2)+\eta .
\]
This follows by adding and subtracting \(\widehat J_1J_2\) and then including the residual. The independent arithmetic check rounds bounds upward to multiples of \(1/D\).

For \(t=P,T-P\) the matrix \(W=tL/4096\) has norm at most \(1/200\), since \(\|L\|\le61\). Starting at \(I\), perform the fifteen updates \(J\mapsto I+WJ/k\) for \(k=15,14,\ldots,1\). Each update carries forward the previous error multiplied by \(1/(200k)\), then adds \(\eta\). The omitted exponential series is bounded by \(2(1/200)^{16}/16!\), by comparison with a geometric series. Twelve squarings and the product bound give
\[
 \|F-\widehat F\|,\ \|G(T)-\widehat G\|\le10^{-38},
 \qquad \|\widehat F\|,\ \|\widehat G\|\le8 .
\]
For \(\delta=s-T\), use \(G(s)=\exp(\delta L)G(T)\). The linear approximation \((I+\delta L)\widehat G\) has error at most
\[
 (1+61h)10^{-38}+8(61h)^2 .
\]
Indeed the exponential remainder beginning at degree two has norm at most \((61h)^2/[2(1-61h)]\le(2/3)(61h)^2\), and \(\|G(T)\|\le8+10^{-38}\le9\). The stored endpoint approximations \(\widehat G_\pm\) therefore have error at most \(10^{-35}\), including rounding. The uncorrected \(\widehat G\) has error at most \(10^{-24}\) throughout the bracket.

Now set \(N(s)=S-G(s)F\). The stored matrix \(\widehat N\) and a rational matrix \(K\) satisfy
\[
 \|S-\widehat G\widehat F-\widehat N\|\le\eta,\quad
 \|I-K\widehat N\|\le\eta,\quad \|K\|\le10.
\]
The product bounds yield \(\|N(s)-\widehat N\|\le10^{-22}\), hence \(\|I-KN(s)\|\le1/2\). The Neumann series shows that \(KN(s)\) is invertible, and therefore so is \(N(s)\) in finite dimension. The unique solution \(X(s)\) to the linear closure equation is continuous and obeys
\[
 \|X(s)-x\|\le2\|K(Sx-V(x,s))\|
\]
for any trial \(x\).

At each endpoint, and at the center for use throughout the bracket, the stored trial states \(x_*,y_*,v_*\) satisfy \(\|x_*-e\|\le2\), \(\|y_*\|\le1\), and
\[
 \|\widehat F(x_*-e)+e-y_*\|,\quad
 \|\widehat G_{\rm trial}y_*-v_*\|,\quad \|Sx_*-v_*\|\le\eta .
\]
Here \(\widehat G_{\rm trial}\) is the appropriate endpoint approximation or the uncorrected center approximation. If its error is \(d\), then
\[
 \|X(s)-x_*\|\le20[2\eta+d+9(2\cdot10^{-38}+\eta)] .
\]
At the two endpoints this is less than \(3\cdot10^{-33}\). The trial values of angle 0 are respectively below \(-10^{-29}\) and above \(10^{-29}\). The intermediate value theorem gives an exact \(s\) at which \(X=X(s)\) has angle 0 equal to zero. Using \(d=10^{-24}\) for the center columns \(\widehat X,\widehat Y,\widehat V\) gives
\[
 \|X-\widehat X\|\le10^{-21},\quad
 \|Y(X)-\widehat Y\|,\ \|V(X,s)-\widehat V\|\le10^{-20}.
\]
In particular \(b=Y(X)_{y_0}>0\) (approximately \(0.044872851614\)). The precise value is fixed by this root.

## 3. The prescribed events are the physical first hits

The endpoint enclosures at \(X,Y(X),V(X,s)\) give
\[
 v_0,-v_3\ge2/25,\qquad y_1,y_2,-y_4,-y_5,-y_6\ge3/50 .
\]
We need the corresponding strict signs throughout both intervals. For a homogeneous solution \(q=(y,v,z,w)\), define
\[
 H(q)=\sum_i[y_i^2+(v_i+w/32)^2]+\frac{25w^2}{1024}+\frac{35z^2}{32}.
\]
Differentiation, using \((v_i+w/32)'=-y_i-3v_i/5\), gives
\[
 \frac{d}{dt}H(q)=-\tfrac65\sum_i v_i^2-w^2/16 .
\]
On each flight the second derivative of the state solves the homogeneous equation. Its initial values on the two flights are \(L^2(X-e)\) and \(L^2Y(X)\). Both have energy below 36: multiplying the center columns twice by \(L\) and allowing an error \(61^2\cdot10^{-20}\) in every resulting coordinate gives upper bounds \(29.107\) and \(26.965\), respectively. Consequently \(|y_i''|\le6\), and Cauchy–Schwarz applied to \(v_i=(v_i+w/32)-w/32\) gives \(|v_i''|\le6\sqrt{1+1/25}<7\).

A scalar function with second derivative bounded in absolute value by \(M\) on a flight of length \(l\) differs from its endpoint chord by at most \(Ml^2/8\). This follows by comparing with the two parabolas obtained by adding and subtracting \(Mt(l-t)/2\) from the chord. Here \(l\le281/1000\), so the losses for the angles and velocities are strictly smaller than \(3/50\) and \(2/25\), respectively. Thus \(y_0\) increases strictly from zero through \(b\), and \(y_3\) decreases strictly to zero at the end of the coast. All other pendula remain on their waiting sides. The chosen events are transverse, in the required order, and at each the prescribed new controller is admissible immediately to the right.

## 4. Motion of the events and stability

Hold \(b\) fixed. Starting near \(X\), integrate to the hit of \(y_0=b\), then to the hit of \(y_3=0\), and apply \(S^{-1}\). Denote this return by \(R_A\). To differentiate one may extend the smooth fields on both sides of their switching surfaces and impose the two hit equations in succession. On each fixed finite flight the smooth dependence of the ODE on the initial state, time and \(A\) follows from its integral equation: the linearization in the unknown path is the identity minus a Volterra operator whose \(k\)th power has norm at most \((Cl)^k/k!\) for a bound \(C\) on the spatial derivative. Its inverse is therefore given by a convergent series. The implicit function theorem on the two scalar hit equations applies because each terminal angular velocity is nonzero. This defines a continuously differentiable return in an ambient neighborhood, with both durations free to vary.

At \(A=0\) let \(\ell_j\) extract angle \(j\), and let \(f_0=L(Y(X)-e)\) and \(f_3=LV(X,s)\) be the incoming fields. A variation \(\xi\) of a fixed-duration endpoint changes its hit time by \(-\ell_j(\xi)/\ell_j(f_j)\). The derivative of the actual endpoint is consequently obtained by applying
\[
 Q_j=I-\frac{f_j\ell_j}{\ell_j(f_j)},\qquad
 B=D_xR_0(X)=S^{-1}Q_3G(s)Q_0F .
\]
This calculation keeps the dependence on the start of the second flight through the first hit.

Here is the last finite estimate. The stored fields \(\widehat f_j\) differ from \(f_j\) by at most \(d_f=61\cdot10^{-20}+\eta\). For each trial vector \(u_j\) for \(f_j/\ell_j(f_j)\), direct integer products verify
\[
 |\ell_j(\widehat f_j)|-d_f\ge1/10,\qquad
 \frac{\|\ell_j(\widehat f_j)u_j-\widehat f_j\|+
 d_f(1+\|u_j\|)}{|\ell_j(\widehat f_j)|-d_f}\le10^{-15}.
\]
By the triangle inequality the second expression bounds the error of \(u_j\), so it also bounds the error of \(I-u_j\ell_j\) as an approximation to \(Q_j\). Form approximations to \(Q_0F\) and \(Q_3G(s)\), multiply in the indicated order, and apply \(S^{-1}\). The product estimate of Section 2 gives error at most \(10^{-12}\) for \(B\). Eight successive squarings with the same error recursion give
\[
 \|\widehat{B^{256}}\|<1/4,\qquad
 \|B^{256}-\widehat{B^{256}}\|<1/250.
\]
In particular \(\|B^{256}\|<1\).

The identity \((I-B)\sum_{j=0}^{255}B^j=I-B^{256}\) now shows that \(I-B\) is invertible. Since \(R_0(X)=X\), the implicit function theorem gives a fixed point \(X_A\) for all sufficiently small positive \(A\). Every return ends on the recentered section \(y_0=0\), so \(X_A\) is on that section. All strict signs persist on the compact normalized flight intervals by continuity, and both durations stay positive. The exact nonlinear flights are consequently legal. Choosing \(A\) smaller if necessary gives \(0<Ab<\pi\) and keeps every physical angle strictly between \(-\pi\) and \(\pi\).

At \(X_A\) the derivative of \(R_A^{256}\) remains strictly contractive. A small closed ball about \(X_A\) is thus mapped into itself by this iterate with Lipschitz constant \(\kappa<1\), which can be taken positive. Shrink the ball so that each of the finitely many intermediate iterates is defined, has bounded derivative and stays in the neighborhood where the signs and duration bounds hold. Writing \(n=256k+j\), \(0\le j<256\), gives
\[
 \|R_A^n(x)-X_A\|\le C_1\rho^n\|x-X_A\|,\qquad
 \rho=\kappa^{1/256}<1.
\]
The same estimate with a larger constant holds throughout the two flights following return \(n\) when each is compared with the reference flight at the same fraction of its elapsed duration. Indeed, these paths depend continuously differentiably on the initial state, uniformly for a time fraction in \([0,1]\). The label and sign changes preserve the norm.

## 5. A complete attracting orbit and its cluster count

Fix such a positive \(A\) and restore the physical coordinates. Write \(d_A\) for the sum of the two durations on the fixed orbit. Appending copies of the two flights transformed by \(S,S^2,\ldots\) gives a complete solution of period \(\mathcal T=14d_A\). Mechanical coordinates agree at the joins, the controller takes its outgoing value at each switch, and positive flight durations make the partition locally finite. The right-admissibility inequalities hold everywhere, including at the joins.

To see that the stability estimate applies at every initial phase, take a reference point a fraction \(u\) of the way through either flight. Invert the smooth unconstrained flow for the corresponding fixed elapsed time. For nearby mechanical data this gives a nearby virtual flight start. Its distance from the reference start is bounded by a constant times the initial discrepancy: the derivative in the initial state of a fixed-time flow is invertible by solving its variational equation backward. The two hit charts, or just the second chart during coasting, now give the remainder of the present pair. Keep only the path from the given data onward. The strict signs and right-admissibility ensure that the next prescribed hit is still ahead of the starting point: with increasing \(y_0\) the push has \(0\le y_0<b\), and with decreasing \(y_3\) the waiting controller requires \(y_3>0\). These tests remain valid arbitrarily close to a switch. At the switch itself one uses the outgoing controller.

The inverse-flow charts and hit charts cover the closed interval of reference fractions on each flight. A finite subcover therefore bounds the initial discrepancy allowed, the Lipschitz constants for the remainder and its endpoint, and the remainder duration uniformly. In comparing paths on the remainder, match each point with the corresponding fraction on the entire reference flight. The comparison phase is free, so it need not equal the reference starting phase plus elapsed time. The endpoint, recentered, lies on the section inside the ball of Section 4. The positive lower bound on later durations yields a complete forward trajectory. If the remainder lasts at most \(T_0\) and each later pair at most \(T_1\), any time in pair \(n\), starting at \(n=0\), satisfies \(t\le T_0+(n+1)T_1\). Thus \(\rho^n\le\rho^{-1-T_0/T_1}\exp(-\lambda t)\) for \(\lambda=-\log(\rho)/T_1>0\). Increasing the constant also covers the initial remainder and the fixed rescaling to physical units.

This bound applies to every admissible complete solution from those data. On intervals of constant controller, uniqueness follows from the smooth ODE. Subdividing a flight without changing the controller has no effect. A change before the constructed event would violate the reset rule; continuing the old controller beyond a transverse outward crossing would violate its closed admissibility region. The new controller at that crossing is forced. Comparing the two locally finite partitions on each compact time interval accordingly gives agreement for all forward times. We have proved that for some uniform radius and \(C\ge1\), at every initial phase \(\theta\) and all compatible nearby physical states \(p_0\), solutions exist and at every \(t\ge0\) there is a phase \(r\in[0,\mathcal T]\) satisfying
\[
 \|x_{\rm phys}(t)-x_{\rm orbit}(r)\|
 \le C e^{-\lambda t}\|p_0-x_{\rm orbit}(\theta)\|.
\]

Finally, each push advances the label by three modulo seven and reverses the sign. All fourteen possible label and sign pairs occur exactly once among the onsets of one period. A return to the initial state and controllers would require pendulum 0 to be pushing positively at angle zero. Its angle is strictly increasing on that push, so only the onset qualifies. This proves primitiveness. Every label has a positive and a negative push, and strict continuation past the threshold on the following coast gives the required excursions on both sides. At an onset the sole pushed label differs in controller history from every other label. The identity labeling thus gives seven clusters, and odd cardinality excludes a fixed-point-free involution. These are the required properties of the existential motion.
