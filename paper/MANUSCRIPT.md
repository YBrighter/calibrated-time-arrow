# Sharp Comparison Horizons for Calibrated Hidden Markov Observations of Continuous-Time Irreversibility

P10-R01 | AI-Native Science | 2026-11-28 | Private candidate manuscript

## Abstract

Can a calibrated noisy sensor distinguish an irreversible hidden Markov dynamics from a reversible continuous-time dynamics using a finite observation window? For a common stationary distribution and a common strictly positive, row-separating sensor of rank $r$ on $n$ states, a nonsingular non-reversible sampled transition is distinguishable from every reversible positive-semidefinite comparator by a word of length at most $2(n-r)+1$, for $2\le r<n$. The bound is attained over the class of rank-$r$ sensors by genuine continuous-time Markov chains. The singular positive-semidefinite case needs an oblique-compression argument, whereas reversible continuous-time sampling gives positive definiteness directly. The bound concerns comparison of two calibrated models; an observation-reversal witness can require one more symbol. A longer window of length $2(n-r)+3$ gives a uniform inverse Lipschitz estimate on a class with a common positive singular-value floor. Bounded generator exit rates supply this floor but do not eliminate stroboscopic aliasing. A three-state circulating generator can give exactly the same sampled law as a reversible generator. In a sufficient nonaliasing regime and with additional mixing assumptions, the long-window bound implies quantitative KL and testing estimates.

**Reading guide.** Parts I–III give the finite-word result, its sharpness and the distinction from a reversal witness. Part IV proves the quantitative inverse and sampling obstruction. Part V records the evidence and related work. Throughout, the state space, the observation alphabet, calibration and stationary distribution are fixed within a model comparison. Symbols `*`, `<x,y>` and `||·||` refer to the weighted Hilbert adjoint, inner product and operator norm respectively; `1` is the constant function with norm one. PSD means self-adjoint positive semidefinite, SPD means positive definite, and DB means detailed balance (ordinary reversal). All word probabilities include stationarity at the first observation; length counts emitted symbols, not transitions. The time interval between observations is $\tau>0$.

| Question | Window / conclusion |
|---|---|
| Distinguish sampled non-DB P from calibrated DB PSD Q | $2(n-r)+1$; worst case over rank classes |
| Witness non-reversibility of P by a word and its reversal | $2(n-r+1)$, attainable |
| Uniform long-word inverse when both transitions have singular floor $s>0$ | $2(n-r)+3$ |
| Rank $r=n$ | Two observations recover the sampled transition |
| Generator non-DB but sampled DB | Can be indistinguishable at every length |

The first row includes a singular PSD null, which need not have a Markov logarithm. The first two rows do not claim per-sensor sharpness at every intermediate rank. The third row is not a quantitative estimate at the first row's shorter window. The last row concerns the generator, not a failure of the sampled-transition theorem.

This editorial manuscript derives from the precise P10-E01 mathematical objects and P10-D02/C02 constructions. P10-Z01 independently rederived the original claims within stated conditions; its review targets remain the original records, not this new manuscript. The source map is in [SOURCES.md](../SOURCES.md) and [provenance/manifest.json](../provenance/manifest.json).

## Part I. Exact comparison theorem

### Statement and observation contract

Let n>=3, let E be a fixed finite-alphabet strictly positive row-stochastic emission matrix with pairwise different rows, rank 2<=r<n, and let pi>0 be a common stationary distribution. All operators are real on H=L²(pi), with adjoint *, normalized constant vector 1. Let P be row-stochastic, stationary, nonsingular and non-self-adjoint, and Q be row-stochastic, stationary, self-adjoint and PSD (possibly singular). Emissions are conditionally independent given the hidden path, at a fixed discrete observation interval. Put d=n-r, h=d+1, ell=2h. Then there exists a word of length at most 2h-1 on which P and Q differ. This is a **comparison** bound, not the reversal-witness bound for P alone. The worst case over calibrated sensors of rank r and common pi is sharp by D02's all-rank sampled CTMC construction, proved below in Part II; the lower applies to every fixed distinct rank-two sensor/pi, and every fixed codimension-one sensor/pi, but for intermediate ranks only existential sensors are established. No universal sharpness claim for every fixed intermediate-rank E. When r=n length two determines K; no claim for duplicate rows or singular P. For genuine reversible continuous-time null G_Q=G_Q*, Q=exp(tau G_Q) is SPD, regardless of reducibility; any real CTMC P=exp(tau G_P) is nonsingular. Require sampled P != P* (generator irreversibility need not imply this: see Part IV).

### I.1. Truncated word relations and maximal growth

Write D_a=diag(E_:a), sum D_a=I. Define f^K_empty=1 and f^K_{aw}=D_a K f^K_w, so p_K(w)=<1,f^K_w>. Denote U^K_j=span{f^K_w: |w|<=j}. These are nested, U_1=col E of dimension r, and U_{j+1}=span_a D_a K U_j (empty vector is in that span). For invertible K, if U_{j+1}=U_j, this space is invariant under every D_a K, their sum K and K^{-1} (finite dimension). Hence invariant under D_a, and contains 1. Choose a real linear combination D of D_a with pairwise distinct diagonal entries (avoid finitely many proper hyperplanes because E rows distinct). Its powers on 1 span H by Vandermonde; thus plateau only at dimension n. It follows U_h^P=U_h^{P*}=H.

The key exact word identities are

 p_K(rev(u)v)=<f^{K*}_u,K f^K_v>,
 p_K(rev(u) a v)=<K* f^{K*}_u,D_a K f^K_v>.

They also hold when one or both words are empty, using stationarity. Suppose all word probabilities through 2h-1 agree. For a linear combination of words of length <=h-1, a relation sum c_w Q^{1/2} f^Q_w=0 implies sum c_w f^P_w=0: pair with every f^{P*}_v, |v|<=h, using first identity and P invertible. Conversely, if sum c_w f^P_w=0, pairing with the same coefficients on the left gives ||sum c_w Q^{1/2} f^Q_w||²=0 by PSD. Similarly for P*. Thus at each j<=h-1 the three systems f^P, f^{P*}, Q^{1/2}f^Q have exactly the same linear relations. This defines two linear maps F,G on U^Q_{h-1}, sending f^Q_w to f^P_w and f^{P*}_w, respectively, with common kernel U^Q_{h-1} intersect ker Q; restrictions to each U^Q_j have the same kernel rule. In particular F=G=I on U_1, Q is injective there. Each map preserves <1, .> on its domain by word equality. For j<h-1 and x in U^Q_j,

 F Q x=P F x,    F D_a Q x=D_a P F x,
 G Q x=P* G x,   G D_a Q x=D_a P* G x.                 (1)

If dim U^P_{h-1}=n, Q has rank n and all three U_{h-1}=H. Repeat the relation argument for words of length <=h, pairing now against full left U_{h-1}, and extend F to them consistently. Equation (1) then holds on all H: FQ=PF and F D_a Q=D_a P F, hence F commutes with D_a as Q invertible. Joint diagonal algebra separates coordinates, so F diagonal in state coordinates; F1=1 makes F=I and P=Q. Contradiction. (No need to infer equivalence merely from a rank count.)

Otherwise dim U^P_{h-1}=n-1. Growth is then exactly one per level j>=1 through h-1 for P,P*, and dim Q^{1/2} U^Q_j=r+j-1. Consequently rank Q>=n-1; if Q singular its kernel is exactly one-dimensional. This leaves two cases.

### I.2. No kernel encounter: positive-definite case and an additional PSD subclass

If ker Q intersect U^Q_{h-1}=0, U^Q_j grows by exactly one. Suppose F=I on U^Q_j for some 1<=j<h-1. Then rank(F-I)|_{U^Q_{j+1}}<=1. For any x in U^Q_j, let y=P x-Q x. Equation (1) says y=(F-I)Qx and D_a y=(F-I)D_a Qx. If y!=0 all D_a y lie on its one-dimensional line. Then y is a joint eigenvector of D_a, hence supported on a single coordinate. But y is centered since P,Q share pi, impossible. Thus y=0 for every x and F fixes the spanning vectors D_a Qx, proving F=I on U^Q_{j+1}. Repeat for G. At h-1, all three word spaces coincide in a common hyperplane U containing 1. H equality up to 2h-2 implies compression P|_U equals Q|_U; it is symmetric positive definite because Q PSD and injective on U. Central-symbol equality through 2h-1 gives equality of the U block of P D_a P and Q D_a Q; sum over a gives equality of the U block of P² and Q². The final codimension-one algebra holds for this arbitrary hyperplane U:

 Write P=[[C,b],[d*,e]], Q=[[C,s],[s*,t]] relative to U and unit z in U^perp. Then bd*=ss*. Let w_a=proj_U D_a z, v_a=Cw_a. Some w_a!=0: otherwise z a joint eigenvector but centered. Central equality after cancellation gives (b-s)v_a*+v_a(d-s)*=0. If s=0, b=0 or d=0 from outer product equality, then both vanish using v_a!=0. If s!=0, b=lambda s,d=lambda^{-1}s, lambda real nonzero. If lambda!=1 then projection orthogonal to s forces v_a parallel to s; equation reduces to lambda+lambda^{-1}-2=0, impossible. Thus b=d=s. P=P*, contradiction.

This already solves all nonsingular PSD comparators, and in particular all reversible CTMC comparators, with no restriction on E beyond calibration, rank and row separation.

### I.3. Singular kernel encounter: forward and reverse maps still agree

Suppose rank Q=n-1 and ker Q=span{z} intersects U^Q_{h-1}. Choose unit z; Qz=0 and <1,z>=0. There is a first level j=k+1 with z in U^Q_j. Since Q injective on U_1, k>=1. Prior to this encounter the no-kernel induction gives F=G=I on U^Q_k=:V. At the encounter U^Q_{k+1} has dimension dim V+2, while effective rank grows by one. Fz=Gz=0.

For each x in V set q=Qx, y=Px-q, y'=P*x-q. From H equality on words <=k on both sides, y,y' are orthogonal to V. Also q perpendicular z. Equation (1) gives (F-I)D_a q=D_a y, (G-I)D_a q=D_a y'. Both F-I and G-I have rank at most two on U^Q_{k+1}. If all y=0, F-I vanishes on a spanning set, contradicting Fz=0. Fix any x with y!=0. The span of D_a y has dimension at least two, by the same centered-joint-eigenvector argument. Hence it is precisely im(F-I), of dimension two, containing -z, and ker(F-I)=V on U^Q_{k+1}. There is g in the column span of E such that D_g y=-z. As (F-I)D_g q=(F-I)z=-z, z=w+D_g q for w in V. Applying G-I gives D_g y'=-z too. Now

 <y,z>=<y,w>+<D_g y,q>=-<z,q>=0,

 and likewise y' perpendicular z. Both y,y' nonzero. The images of F-I and G-I are respectively span(y,z) and span(y',z), so for each a there are scalars alpha_a,beta_a,alpha'_a,beta'_a with

 D_a y=alpha_a y+beta_a z,   D_a y'=alpha'_a y'+beta'_a z.

On the support of z, both y_i and y'_i equal -z_i/g_i, necessarily nonzero. Their restrictions to this support are linearly independent of z restricted there: proportionality would contradict <y,z>=0 and nonzero restriction. Therefore comparison of the above equations on that support implies alpha_a=alpha'_a and beta_a=beta'_a for every a. Outside the support, a nonzero coordinate of either y or y' must have E row exactly (alpha_a)_a. Row separation permits at most one such coordinate. Since y-y' is centered and vanishes on the support, it must vanish everywhere. If instead y=0 for a given x, then D_a q in ker(F-I)=V for all a (the rank-two kernel was established using at least one nonzero y), so D_a y'=0, hence y'=0. Thus y=y' for every x in V and F=G on the whole U^Q_{k+1} by spanning.

After the encounter z remains in every U^Q_j, so each subsequent growth is exactly one. If F=G on U^Q_j, rank(F-G) on U^Q_{j+1}<=1; for any x in U^Q_j, y=(P-P*)F x=(F-G)Qx and D_a y=(F-G)D_a Qx. Again nonzero y would be a centered common eigenvector. Hence F=G on U^Q_{j+1}. This proves F=G on U^Q_{h-1}=H, because dim effective space n-1 and it contains the null line. Importantly F need not be identity in this case; treating it as identity is unjustified.

### I.4. Singular endgame: the oblique-compression obstruction

Let F now denote the common map H -> U:=U^P_{h-1}=U^{P*}_{h-1}, surjective onto a hyperplane. It fixes 1 and preserves the mean, so F^*1=1 (adjoint between U and H). Let C be the U-compression of P. First word identity and F=G yield Q=F^* C F. By surjectivity, Q symmetric implies C symmetric; for nonzero x=Fv, <x,Cx>=<v,Qv>>0 since ker F=ker Q, proving C SPD. Central word equality yields

 F^* P D_a P F=Q D_a Q

 (where F is also naturally viewed as mapping into H). Define maps A=P*|_U C^{-1}, B=P|_U C^{-1} from U to H. Surjectivity of F and substitution of Q=F^*CF give

 A^* D_a B= F D_a F^*.                                (2)

In H=U direct sum span(z_P), unit z_P centered, write P=[[C,b],[d*,e]]; A=incl_U+z_P b'^*, B=incl_U+z_P d'^*, with b'=C^{-1}b,d'=C^{-1}d. They are centered, since C1=1 and P/P* preserve constants. Sum (2) over a:

 A^*B=I+b'd'^*=F F^*=:J_0>0.                          (3)

If b'=d', P=P*, done. Else symmetry implies b'=beta u,d'=delta u for a centered unit u in U and real beta!=delta (allows one zero). Symmetry of (2) then implies proj_U D_a z_P parallel to u for every a (the skew part is the exterior product of d'-b' and this projection). Choose separating D in the real span of D_a; self-adjoint diagonal D has cyclic vector 1. On W0=U intersect u^perp, u, z_P its blocks are

 D = [[D0,w,0],[w*,a,c],[0,c,t]].

Here W0 contains 1, and w cannot be zero (then W0 invariant, contrary to cyclicity). Let g=1+beta delta>0 by (3); J_0=I+(g-1)uu*. Normalize A0=A J_0^{-1/2}, B0=B J_0^{-1/2}, W=F^* J_0^{-1/2}. Then A0^* B0=I, W^*W=I, W1=1, A0 1=B0 1=1. In particular

 M=A0^* D B0=W^* D W

 is symmetric; its W0,u off-diagonal is w/sqrt(g), and m=<u,Mu>. A0 u=(u+beta z_P)/sqrt(g), B0 u=(u+delta z_P)/sqrt(g); both maps are identity on W0. Complete B0 and A0 to biorthogonal bases with right r0=(-beta u+z_P)/sqrt(g) and left l0=(-delta u+z_P)/sqrt(g), respectively. Then A0^*r0=B0^*l0=0, <l0,r0>=1. In this basis D is similar to

 D'=[[M,b0],[c0*,t0]],  b0=A0^* D r0, c0=B0^* D l0.

In an orthonormal basis extending W it is represented by D''=[[M,s0],[s0*,t0']], with same M. The lower scalars coincide by trace. Both representations have the same characteristic polynomial; their root-coordinate vector (1 in U, 0) corresponds to physical 1 on both right and left, since all the added vectors are centered and the embeddings and their adjoints fix the root. Thus their scalar resolvents at the root coincide. For R(lambda)=(lambda I-M)^{-1}, the two Schur denominators agree as rational functions by the determinant identity, and block inversion of the scalar resolvent gives

 [<1,R b0>][<1,R c0>] = [<1,R s0>]^2.                (4)

All entries real rational in lambda. No division at an eigenvalue is needed; identities are on the resolvent set and then rationally extended.

The W0 components of b0,c0 are respectively -beta w/sqrt(g), -delta w/sqrt(g). Consequently

 b0=-beta(M-m I)u+b_u u,    c0=-delta(M-m I)u+c_u u,

 where b_u,c_u are their u components. Since <1,u>=0, let f(lambda)=<1,R(lambda)u>. Equation (4) says

 [b_u+beta m-beta lambda][c_u+delta m-delta lambda] f(lambda)^2
      = <1,R(lambda)s0>².                             (5)

The right side is not identically zero: otherwise by Schur inversion of D'', the last component of (lambda-D'')^{-1}(1,0) is identically zero, contradicting cyclicity of 1 for D (expand at infinity). Thus f and both affine polynomials are nonzero. A nonzero product of two real affine polynomials is a square of a real rational function only if both constant or both degree one with the same root and positive proportionality (factor multiplicities over R, then nonnegative sign on real nonsingular points). Because beta!=delta, the both-constant case is impossible; exactly one constant gives odd degree and is impossible. Hence b0=kappa c0 with kappa>0 (the affine coefficients determine the vector in span{u,Mu}), and beta,delta are both nonzero.

Scale the last right basis vector r0 by kappa^{-1/2}; corresponding inverse left vector scales reciprocally. The resulting full matrix of D is symmetric, with offdiagonal blocks equal transposes. Let S be this (possibly initially nonorthogonal) basis map and D_s=S^{-1}DS symmetric. Since D and D_s are self-adjoint, S^*S commutes with D_s. Moreover S(1,0)=1 and S^*1=(1,0), so S^*S fixes the root. Cyclicity of the root for D_s implies S^*S=I. In particular B0 is an isometry. Its u column norm gives (1+delta²)/g=1, i.e. delta²=beta delta, thus beta=delta because delta!=0. Contradiction. Therefore P self-adjoint also in the singular-kernel case.

This completes the general PSD upper bound. The singular case is distinct from the simpler SPD proof: no assertion that an arbitrary rank-deficient Q can be replaced by a full-rank one without changing matched words. No assumption of one-dimensional *initial* centered sensor span: the kernel encounter argument handles each x separately and uses rank two of the map difference, not rank two of E.


## Part II. Sharpness by genuinely embeddable models

The preceding theorem is a universal upper bound at fixed calibration. Here we show an attained worst case over the sensor rank class. The proof uses the P10-D02 construction and E01 reconstruction. A moment means the expectation of a product of the scalar sensor values at selected positions (equivalently, the probability of the corresponding selected binary letters). Every binary word is a linear combination of these moments by inclusion-exclusion, so moment matching means equality of the full short-word laws.

For binary E=(x,1-x), arbitrary distinct x_i in (0,1), arbitrary positive pi, orthogonalize 1,x,...,x^{n-1} in L²(pi). D=diag(x) is Jacobi with strictly positive neighbor coefficients c_i: degree argument plus symmetry, leading-coefficient sign. Let j=n-2, P=J+delta(I-J+bR), Q=J+delta(I-J), with J=1 pi^*, b!=0 and R a skew-adjoint unit rotation on modes j,j+1, annihilating other modes. On that plane A=I+bR=[[1,b],[-b,1]] in oriented orthonormal basis; Q terminal block I. Both row stochastic/stationary and strictly positive for sufficiently small delta by entrywise continuity at J; nonsingular. The exact generator formula (P10-D02) is: Pi terminal projection,

 G_P=log(delta)(I-J)+0.5 log(1+b²) Pi+atan(b) R,
 G_Q=log(delta)(I-J).

They preserve 1 and pi, are real with positive off-diagonal entries for sufficiently small delta since leading off-diagonal -log(delta) pi_l diverges. Commuting plane/root decompositions exponentiate to the required matrices. Q generator DB. P sampled non-DB. Thus positivity of eigenvalues/determinant alone not invoked. For sampling interval tau, divide these generators by tau.

Selected binary moments in a window consist of D K^g D ... D with gaps g>=1. Any walk visiting terminal plane must traverse each of j lower cuts twice, requiring at least 2j D factors. With <=2j positions, only single terminal visit with immediate return A11=1 is possible in the minimal walk. Thus all such moments agree; inclusion-exclusion gives all words. At 2j+1 positions choose 2j selected with the spare gap inside terminal: exact difference -b² delta^(2j) product_{i=0}^{j-1} c_i², since A²_11=1-b². Other walks have identical contributions. First comparison is 2j+1=2(n-2)+1. Rank-two multi-alphabet sensors affine in x, so same argument (a separating column/combination exists). For reversal through 2j+1, a terminal visit in 2j selected moments has one diagonal return with gap one or two, unchanged under transpose; all-selected word at 2j+1 in binary is palindromic. At 2j+2, reverse the sets of 2j+1 selected positions with central gaps (1,2) and (2,1). Nonterminal insertions cancel. Terminal difference (A D_top A²-A² D_top A)11 = det(A)(D_top A-A D_top)11 = -2b(1+b²)c_j with this orientation. Multiply by product c_i² and delta^(2j+1); nonzero. Hence first reversal 2j+2. Nonzero moment implies at least one word differs by linear expansion.

Rank padding: active size m=n-r+2, append r-2 deterministic singleton hidden states. Use distinct binary rows on active states and one distinct letter per singleton, then common invertible positive channel (1-t)I+t J_r; rank r, all rows positive distinct. Active and singleton block generators share common block-weighted pi, commute with global J. Add log(eps)(I-J) to each, get true sampled CTMC K=J+eps(K_block-J) with strict positivity and rank n. Independent reset segments imply no difference through active horizon-1 and exact scaling eps^(L-1) at first difference; same for reversal. In active binary family, to use reset proof with a valid stochastic base fix small delta0, write K_delta=J+(delta/delta0)(K_delta0-J), not with a potentially nonstochastic base I+bR. This makes the renewal argument valid. For intermediate ranks this is existence, not every fixed sensor. Rank n length2 direct calibrated inversion; skew-plane construction works, n>=3.

For the padded model the block weights in the active component are positive and the singleton weights are positive; take the active weight and the singleton weights arbitrary, summing to one. The reset factor `eps` is in (0,1). Conditional on the reset locations, successive blocks are stationary and independent. All proper blocks of a word at the first distinguishing length have length below that threshold. Consequently their contributions cancel in the difference, and the no-reset term is exactly `eps^(L-1)` times the original first difference multiplied by the active block weight. Applying the common positive invertible output channel multiplies the vector of length-L probabilities by an invertible tensor power; a nonzero difference survives. The same reasoning holds for reversal because the channel commutes with reversal of positions. These constructions use a valid block generator and a commuting reset generator, so both resulting models are sampled CTMCs, with a reversible null. The active centered modes have nonzero eigenvalues; all singleton and between-block centered modes are multiplied by the positive reset factor. Thus the models meet the nonsingularity condition.

For each fixed codimension-one sensor and positive stationary law, let U=col E, choose unit v in U perpendicular to 1 and unit z perpendicular to U. Set Q=J+delta(I-J) and P=Q+delta b R with R a unit skew rotation on span(v,z) and zero elsewhere. The U-compressions agree, so every length-two law agrees. Their lag-two U-compressions differ by `-delta² b² vv*`, which is detected by some pair of emission columns; hence some word of length three differs after summing over its middle symbol. The same explicit logarithm as in the binary construction yields genuine CTMCs for sufficiently small delta. This proves sharpness for every fixed codimension-one sensor. For intermediate ranks the padding argument proves existence, not universal sharpness for every fixed sensor. At full row rank, the two-time matrix `E^T diag(pi) P E` recovers P by left and right inverses. A positive small skew perturbation of a reversible reset chain gives a non-DB example, so the length-two bound is sharp as well.

## Part III. Comparison versus reversal

For a word w let rev(w) reverse the order of symbols. Reversal of the observation law of P is the observation law of P*, because stationarity and conditional independence give the reversed hidden path with the same emissions. If P and P* agree on every word, then they agree at the longer window in Part IV; the inverse there forces P=P*. Thus a nonsingular non-DB P with row-separating calibration is output-irreversible.

Here is the shorter universal reversal-witness bound, from C02. Use ordinary real state coordinates: T_a=D_a P, alpha=pi^T, beta=1, and `T_w` the ordered product. Define X(w)=(T_w beta, T_rev(w)^T alpha^T) in R^(2n), and the alternating nondegenerate bilinear form omega((x,y),(u,v))=y^T u-v^T x. Then X(aw)=A_a X(w) with A_a=diag(T_a,T_a^T) self-adjoint for omega, and omega(X(u),X(v))=p(rev(u)v)-p(rev(v)u). The space W_j spanned by X(w), |w|<=j, is nested, and W_1 has dimension r since X(a) is the graph of the map D_a 1 -> P^T diag(pi) D_a 1. If a plateau occurs, all A_a preserve that space. Suppose no reversal difference through 2h, h=n-r+1. Then W_h is isotropic, of dimension at most n. If no earlier plateau occurs, growth from r forces dim W_h=n and W_(h-1) codimension one in W_h. Choose a complement vector x. By self-adjointness of A_a for omega and isotropy, omega(A_a x,W_(h-1))=0. Alternation and self-adjointness give omega(A_a x,x)=0. Hence A_a x belongs to W_h^perp=W_h, so W_h is invariant. In either case all later words lie in an isotropic space, and the output law is reversible. Contraposition proves that a nonreversible output has a reversal witness by length 2h. For full row rank the two-time test gives the same bound (2). The binary and padded examples of Part II attain 2h for reversal, while their first difference from the SPD comparison model is 2h-1. An arbitrary reversible comparator without the PSD restriction can match longer (C02 constructs indefinite examples); it is not the null class studied in Part I.

This distinction is operational: comparing with a known calibrated family exploits positivity of its transition spectrum, whereas reversing a word does not use a particular PSD comparator.

## Part IV. Long-window stability, rates and aliasing

Fix n,E,pi as in Part I, sampling interval tau>0. All norms on state space are in L²(pi). Ordinary observed trajectories are stationary. Let h=n-r+1. The following robust argument uses words up to L=2h+1 (two longer than sharp PSD comparison length); it does not establish linear conditioning at the exact sharp horizon.

### IV.1. A Lipschitz inverse on a nonsingular compact class

Let K,K' be stationary row-stochastic matrices with common pi and smallest weighted singular value >=s>0. They need not be reversible. The compact class includes reducible matrices if they obey the floor. For K, form n x m word matrix B_K with columns f^K_w for all words |w|<=h including empty; C_K=B_{K*}. The growth argument in Part I implies full row rank for every such K. By compactness and continuity, b_s=min_K sigma_min(B_K)>0 (smallest of n singular values); same for C_K since K* stays in class. Columns have L² norm <=1, hence operator norm <=sqrt(m). This constant is well-defined by a finite-dimensional optimization with calibrated E, not evaluated numerically here. Let B_K^a have columns f^K_{aw}=D_a K B_K. Define H_K=C_K^* K B_K, H_K^a=C_K^* K B_K^a. Entries equal word probabilities up to lengths 2h and 2h+1. Let eta=max_{|w|<=L}|p_K(w)-p_{K'}(w)|; each H/H^a difference operator norm <=m eta. Write P=K,Q=K' just for this proof (Q not necessarily symmetric). Use F=B_P B_Q^+ where + is right pseudoinverse. Then

 ||B_P-F B_Q|| <= (s b_s)^(-1) m eta,
 ||C_P^*P F-C_Q^*Q|| <= m eta/b_s.

First follows from multiplying H difference by I-B_Q^+ B_Q and left-inverting C_P^*P (min singular >=s b_s); second multiply H difference by B_Q^+. Similarly

 ||B_P^a-F B_Q^a|| <= (s b_s)^(-1) m eta (1+sqrt(m)/b_s),

 because C_P^*P(B_P^a-F B_Q^a)=H_P^a-H_Q^a-(C_P^*P F-C_Q^*Q)B_Q^a and K,D_a are contractions. It follows

 ||F D_a Q-D_a P F|| <= c_1 eta,
 c_1=m(2+sqrt(m)/b_s)/(s b_s²),

 by multiplying on right by B_Q and using the preceding bounds plus B_Q^+. Summing over alphabet size k gives ||FQ-PF||<=k c_1 eta; therefore ||[F,D_a]|| <= (k+1)c_1 eta/s (using Q^{-1}).

Choose a separating real D=sum t_a D_a, diagonal entries separated by gamma=min_{i!=j}|D_ii-D_jj|>0. In orthonormal state coordinates (multiply coordinate vectors by sqrt(pi_i)), offdiagonal Frobenius norm of F bounded by ||[F,D]||_F/gamma <=sqrt(n)(sum |t_a|)(k+1)c_1 eta/(s gamma). F1-1 is bounded by the first inequality at empty word. Write F=diag(F)+F_off, then max_i |F_ii-1| <= (||F1-1||+||F_off||)/sqrt(pi_min), since root vector entries sqrt(pi_i). Hence ||F-I||<=c_2 eta where c_off=sqrt(n)(sum |t_a|)(k+1)c_1/(s gamma) and c_2=c_off+(m/(s b_s)+c_off)/sqrt(pi_min). Finally ||P-Q|| <= ||PF-FQ||+2||F-I|| <= (k c_1+2c_2)eta=:C_s eta. No smallness assumption on eta or invertibility of F was required. In particular max word difference >=||P-Q||/C_s. For sampled P vs any DB Q in class, ||P-Q||>=||P-P*||/2; reversal comparison P vs P* gives full sampled skew directly. Hidden stationary sampled flux J_ij=pi_i P_ij-pi_j P_ji is the weighted skew multiplied on both sides by sqrt(pi), so any fixed finite-dimensional flux norm is bounded by a fixed factor times ||P-P*||.

This is uniform over the nonsingular compact class, though dependence of b_s on s and E is not evaluated; no bound uniform as s->0 or E rows coalesce. D02's fixed-flux near-singular example does not contradict it. At the exact PSD horizon 2h-1, compactness alone still gives positive separation at each nonzero fixed flux if both matrices have a common singular floor; no explicit linear exponent asserted at that horizon.

### IV.2. Bounded CTMC rates and generator aliasing

Let G have nonnegative offdiagonals, row sums zero and stationary pi; max exit rate <=R. For R>0, G=R(S-I) with S stationary stochastic, hence ||G||<=2R by L²(pi) contraction. For K=exp(tau G), ||K^{-1}||<=exp(2tau R), so s=exp(-2tau R) works uniformly. Apply Part I to sampled non-DB alternatives and the Lipschitz word-gap bound above. Bounded rate prevents D02's singular-floor mechanism, but does NOT alone control hidden generator flux from observations.

Exact alias: n=3, uniform pi, clockwise rate a and anticlockwise b, both positive, a-b=4 pi_const/(sqrt(3) tau). On centered plane G has eigenvalues -3(a+b)/2 +/- i sqrt(3)(a-b)/2. At interval tau phase is +/-2 pi_const; K=J+exp(-3(a+b)tau/2)(I-J), exactly equal to reversible generator with rates (a+b)/2 each direction. Nonzero generator flux and identical all-word laws for every calibrated sensor. This uses a finite rate bound R>=a+b, not a near-singular limit. Here pi_const=3.14159..., distinct from stationary distribution. No observation KL lower bound in terms of generator flux alone on all bounded-rate classes.

A sufficient nonalias regime is tau R<pi_const, since Gershgorin locates imaginary parts of tau G within [-tau R,tau R]; principal logarithm log K=tau G (holomorphic functional calculus, eigenvalues strictly within principal strip; also nonnormal Jordan blocks handled by analytic composition). Compactness of generators with this strict rate bound gives a common compact spectral set of K inside the slit plane away from 0/negative real axis, and a fixed finite contour there surrounding it. Matrix resolvent identity integrated against log on contour gives ||G-G'||<=C_log ||K-K'|| for all such generators with finite C_log depending on tau,R,pi,n and contour resolvent supremum on compact class. Thus generator skew/flux also controlled by observation word gap within this nonalias regime, including comparison to reversible G'. Simpler explicit subregime rho=exp(2tau R)-1<1: log series and telescoping powers yield C_log<=1/(tau(1-rho)). No claim that tau R<pi is necessary; alias example may be outside it. If observations at multiple noncommensurate intervals are available, different contract, not analyzed here.

### IV.3. Observable KL rate and testing: additional uniform mixing needed for this estimate

Fix a word length <=L witnessing gap eta. Suppose the null Q has Dobrushin contraction alpha(Q)<=a0<1; for finite irreducible CTMC at tau>0 this holds pairwise, but uniform bounded exit rates alone do not give a common a0. Let X_t=(hidden state, emitted letter); its Markov transition is Q_ij E_jb, Dobrushin <=a0. Let S_T count occurrences of the word in the first T observations, N=T-L_word+1. Changing one X coordinate can affect at most L_word indicators. Couple futures from two possible current X values with maximal coupling each step; probability of mismatch at lag j <=a0^j, so each Doob martingale conditional increment for S_T has conditional range <=L_word/(1-a0). Conditional Hoeffding lemma iterated gives log E_Q exp(lambda(S_T-E_Q S_T)) <= lambda² T L_word²/[8(1-a0)²]. This mgf for observed statistic holds under hidden-observation joint law and hence observed marginal. Variational KL for observed P^T versus Q^T, optimizing lambda of either sign, yields

 D_KL(P^T||Q^T) >= 2 N² eta² (1-a0)²/(T L_word²).

Therefore liminf T^{-1} D_KL >=2 eta²(1-a0)²/L² >= 2 (1-a0)² ||P-Q||²/(L² C_s²). For sampled non-DB P against DB Q the bound in terms of ||P-P*|| is (1-a0)² ||P-P*||²/(2 L² C_s²). Under the nonalias restriction generator flux has analogous bound with C_log. Without uniform mixing, still finite-length KL>=2 eta² by data processing/Pinsker; do not claim this rate constant uniform from bounded rates alone. No assertion that uniform mixing is logically necessary for all possible lower bounds; it is sufficient for this proof.

If alternatives also satisfy a0, concentration of empirical word frequencies, union over finitely many words and distance to null probability vectors gives uniform test using O(eta_min^-2 log(m_L/error)) samples for observable gap >=eta_min; m_L number of words <=L, constants depend on L,a0. At fixed E,pi,n,s,a0 this gives O(flux_threshold^-2) for sampled skew-separated composite hypotheses (or generator skew in nonalias regime). Matching Omega(threshold^-2) holds for any class containing an interior reversible CTMC G0=c(J-I) and small skew perturbations G0+epsilon R0, with R0 centered nonzero skew on a two-plane. Rates positive, fixed pi, fixed rate/mixing bounds if base lies strictly inside them; sampled flux Theta(epsilon) by commuting with J; stationary hidden path KL O(T epsilon²) by smooth positive K0 and Taylor, observed KL no larger. Pinsker gives matching minimax lower for these classes. For fixed pair, this upper/lower statement is not the same as D02's high-order delta exponent where generator rates diverge and the singular floor vanishes. No universal minimax across varying calibration, n, s, rates, or arbitrary class geometry; no explicit optimal dependence on b_s or sharp-window conditioning.

## Part V. Evidence, scope and prior work

Run `python -B reproduce/run.py` from the repository root. It executes the unchanged E01 and Z01 finite-check scripts and compares their stdout byte-for-byte to the original expected logs. E01 examines 14 cases and 23,056 words, including ranks 2 to n-1 and nonuniform stationary laws, with exact rational arithmetic and symbolic block identities. Z01 provides a separately constructed four-state example (126 words, first comparison length 5 and first reversal length 6) and symbolic four-dimensional oblique identities. Finite tests corroborate specific examples and identities; Parts I–IV provide the general analytic arguments. The exact generator embedding is established analytically for sufficiently small parameters, not by asserting that every test matrix has a numerically validated Markov logarithm.

The HMM rank/realization method is classical; see Vidyasagar (2011). More general HMM identification under full-rank ergodic transitions and distinct state-dependent distributions is established by Alexandrovich, Holzmann and Leister (2016). Nonuniqueness of matrix logarithms under sampling and principal-log conditions are established topics in system identification (Yue, Thunberg and Gonçalves, 2016). Our specific mathematical focus is the calibrated comparison horizon against a PSD reversible null, its rank-dependent sharpness and the stated observation-level quantitative bounds. This bounded bibliographic check is not a priority search; the two Z01 priority reviews are explicitly insufficient. No external empirical application or formal proof certification is reported. The longer-window and mixing conditions are indispensable to the stated quantitative proof; the short-window theorem is exact equality-based. The generator obstruction shows why nonzero hidden continuous-time flux need not be observable at fixed intervals. This is a comparison theory for stationary finite-state hidden Markov observation laws, not a theorem about thermodynamic dissipation or hidden parity implementations.

References and immutable original objects: [SOURCES.md](../SOURCES.md). For exact review scope see [reviews/STATUS.md](../reviews/STATUS.md).
