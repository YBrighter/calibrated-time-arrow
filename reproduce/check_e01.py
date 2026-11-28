"""Independent rational state-coordinate D02 certificates, plus symbolic oblique endgame identity.
No predecessor science code executed. Finite tests are not the general proof."""
import sympy as s
from itertools import product
from math import lcm
R=s.Rational

def family(n,weights=None):
 pi=s.Matrix([R(i,sum(weights)) for i in weights]) if weights else s.ones(n,1)/n
 W=s.diag(*pi); one=s.ones(n,1); J=one*pi.T
 x=s.Matrix([R(i+1,n+2) for i in range(n)]); vs=[]
 for k in range(n):
  v=s.Matrix([z**k for z in x]);
  for u in vs:v-=u*(u.T*W*v)[0]/(u.T*W*u)[0]
  vs.append(v)
 u,v=vs[-2:]; skew=(u*v.T-v*u.T)*W
 # rational skew with arbitrary nonzero terminal angular magnitude, scale max entry
 skew=skew/max(abs(z) for z in skew)
 delta=R(1,100*n*n); Q=J+delta*(s.eye(n)-J); P=Q+delta*skew
 E=x.row_join(one-x)
 assert all(z>0 for z in P) and P*one==one and pi.T*P==pi.T and Q*one==one and pi.T*Q==pi.T
 assert P.det()>0 and Q.det()>0 and W*Q==Q.T*W and W*P!=P.T*W
 assert E.rank()==2
 return P,Q,E,pi

def pad(n,r):
 m=n-r+2;P,Q,E,pi=family(m);P=s.diag(P,*([1]*(r-2)));Q=s.diag(Q,*([1]*(r-2)))
 E=s.diag(E,s.eye(r-2)) if r>2 else E
 E=E*(R(9,10)*s.eye(r)+s.ones(r,r)*R(1,10*r))
 pi=s.ones(n,1)/n;J=s.ones(n,n)/n;eps=R(1,13)
 P=J+eps*(P-J);Q=J+eps*(Q-J)
 assert E.rank()==r and all(z>0 for z in E) and len(set(map(tuple,E.tolist())))==n
 return P,Q,E,pi

def integer_matrix(M):
 den=lcm(*[int(z.q) for z in M]);return [[int(z*den) for z in row] for row in M.tolist()],den

def laws(P,E,pi,L):
 T=[s.diag(*E[:,i])*P for i in range(E.cols)]
 den=lcm(*[int(z.q) for t in T for z in t]);Ts=[[[int(z*den) for z in row] for row in t.tolist()] for t in T];pv,pd=integer_matrix(pi.T);pv=pv[0];d={():pv};out=[]
 for k in range(1,L+1):
  d={w+(a,):[sum(v[i]*Ts[a][i][j] for i in range(P.rows)) for j in range(P.rows)] for w,v in d.items() for a in range(E.cols)}
  out.append(({w:sum(v) for w,v in d.items()},pd*den**k))
 return out

def check(P,Q,E,pi):
 n=P.rows;r=E.rank();ell=2*(n-r+1);p=laws(P,E,pi,ell);q=laws(Q,E,pi,ell)
 first=None;rev=None;count=0
 for k,((a,d),(b,e)) in enumerate(zip(p,q),1):
  dif=any(a[w]*e!=b[w]*d for w in a);rd=any(a[w]!=a[w[::-1]] for w in a);count+=len(a)
  if dif and first is None:first=k
  if rd and rev is None:rev=k
 assert first==ell-1 and rev==ell,(n,r,first,rev)
 print('n',n,'rank',r,'pair first',first,'reversal first',rev,'words',count,flush=True);return count

total=0
for n in range(3,7):
 total+=check(*family(n));total+=check(*family(n,list(range(1,n+1))))
for n in range(4,7):
 for r in range(3,n):total+=check(*pad(n,r))
print('TOTAL',total,flush=True)
# Exact oblique basis calculation in 3D W0,u,z: use unnormalized columns then compare normalized via symbolic simplification.
b,d,a,c,t,w,m0=s.symbols('beta delta a c t w m0',real=True);g=1+b*d
D=s.Matrix([[m0,w,0],[w,a,c],[0,c,t]])
S=s.Matrix([[1,0,0],[0,1,-b],[0,d,1]])*s.diag(1,1/s.sqrt(g),1/s.sqrt(g))
T=s.simplify(S.inv()*D*S);M=T[:2,:2];assert s.simplify(M-M.T)==s.zeros(2)
assert s.simplify(T[0,2]+b*M[0,1])==0 and s.simplify(T[2,0]+d*M[0,1])==0
assert s.simplify((S.T*S)[1,1]-(1+d*d)/g)==0
lam=s.symbols('lambda');Res=(lam*s.eye(2)-M).inv();root=s.Matrix([1,0]);u=s.Matrix([0,1]);rho=(root.T*Res*u)[0]
assert s.simplify((root.T*Res*T[:2,2])[0]-(T[1,2]+b*M[1,1]-b*lam)*rho)==0
assert s.simplify((root.T*Res*T[2,:2].T)[0]-(T[2,1]+d*M[1,1]-d*lam)*rho)==0
print('symbolic oblique block, affine resolvent factors, Gram norm: pass',flush=True)
