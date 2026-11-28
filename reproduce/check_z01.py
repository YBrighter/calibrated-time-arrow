"""Z01 independent exact finite checks. No proof-by-enumeration claim."""
import sympy as s
from itertools import product
R=s.Rational
n=4; pi=s.Matrix([R(2,10),R(1,10),R(4,10),R(3,10)]); W=s.diag(*pi); one=s.ones(n,1); J=one*pi.T
x=s.Matrix([R(1,9),R(2,7),R(3,5),R(7,8)]); D=s.diag(*x)
# Construct centered degree-2 and degree-3 modes from nullspaces (not Gram-Schmidt).
L=s.Matrix.hstack(one,x); a=(L.T*W).nullspace(); v=a[0]+a[1];
# Choose degree-2 vector specifically as projection of x^2 onto complement to degree <=1.
x2=x.applyfunc(lambda z:z*z);v=x2-L*(L.T*W*L).inv()*L.T*W*x2
z=(s.Matrix.hstack(one,x,v).T*W).nullspace()[0]
assert (v.T*W*z)[0]==0
A=(v*z.T-z*v.T)*W; A=A/(1+max(abs(e) for e in A)); delta=R(1,173)
P=J+delta*(s.eye(n)-J+A);Q=J+delta*(s.eye(n)-J); E=x.row_join(one-x)
assert P*one==Q*one==one and pi.T*P==pi.T*Q==pi.T and min(P)>0 and min(Q)>0
assert W*P!=P.T*W and W*Q==Q.T*W and P.det()!=0
# Right-to-left conditional column recursion with Rational values, independent of E01 integer prefix engine.
def law(K,L):
 ds=[D,s.eye(n)-D]; words={():one}
 for j in range(1,L+1):
  words={ (i,)+w: ds[i]*K*f for w,f in words.items() for i in range(2)}
  yield {w:(pi.T*f)[0] for w,f in words.items()}
ps=list(law(P,6));qs=list(law(Q,6));counts=[]
for j,(p,q) in enumerate(zip(ps,qs),1):
 diff=sum(p[w]!=q[w] for w in p); rev=sum(p[w]!=p[w[::-1]] for w in p);counts.append((j,len(p),diff,rev));print('n=4 nonuniform new calibration:',counts[-1])
assert all(row[2]==0 for row in counts[:4]) and counts[4][2]>0 and all(row[3]==0 for row in counts[:5]) and counts[5][3]>0
# Symbolic characteristic and root-resolvent identities in a W0 of dimension two.
# Use rational (beta,delta) with g>0, no numerical tolerance.
B=s.Matrix([[2,1,0,0],[1,3,4,0],[0,4,5,2],[0,0,2,7]])
lam=s.symbols('lam');root=s.Matrix([1,0,0,0]);u=s.Matrix([0,0,1]);
for beta,delta0 in [(R(1,2),R(3,5)),(0,R(2,3)),(R(-1,4),R(1,2))]:
 g=1+beta*delta0; S=s.eye(4);S[2:4,2:4]=s.Matrix([[1,-beta],[delta0,1]])/s.sqrt(g)
 T=s.simplify(S.inv()*B*S);M=T[:3,:3]; b=T[:3,3]; c=T[3,:3].T;t=T[3,3]; I=s.eye(3);r=root[:3,0]
 assert s.simplify(M-M.T)==s.zeros(3)
 m=M[2,2];assert s.simplify(b+beta*(M-m*I)*u-b[2]*u)==s.zeros(3,1);assert s.simplify(c+delta0*(M-m*I)*u-c[2]*u)==s.zeros(3,1)
 # Characteristic and scalar root adjugate agree exactly (same-root similarity).
 assert s.simplify((lam*s.eye(4)-T).det()-(lam*s.eye(4)-B).det())==0
 assert s.simplify((lam*I-M).det())!=0
 assert s.simplify((lam*s.eye(4)-T)[1:,1:].det()-(lam*s.eye(4)-B)[1:,1:].det())==0
 # Root resolvent numerator factors via adjugate; avoid invert near poles.
 adj=(lam*I-M).adjugate(); f=(r.T*adj*u)[0];assert f!=0
 a=(r.T*adj*b)[0]; cnum=(r.T*adj*c)[0]
 assert s.simplify(a-(b[2]+beta*m-beta*lam)*f)==0
 assert s.simplify(cnum-(c[2]+delta0*m-delta0*lam)*f)==0
 print('oblique 4D exact factor and root cofactor checks:',beta,delta0)
print('independent finite checks PASS; not a proof of universal theorem')
