import numpy as np
from scipy.special import erfc
from scipy.optimize import minimize
from itertools import product
from pathlib import Path
import json
from functools import lru_cache
@lru_cache(None)
def grid(cut):
    s=np.array(list(product(range(-cut,cut+1),repeat=3)),float)
    return s,s[np.any(s!=0,axis=1)]
def cell(y,m):
    a,b,c,d,e=y;l=m**(1/3);u,v,w=l*np.exp([a,b,-a-b]);H=np.array([[u,c*l,d*l],[0,v,e*l],[0,0,w]])
    D=np.zeros((5,3,3));D[0,0,0]=u;D[0,2,2]=-w;D[1,1,1]=v;D[1,2,2]=-w;D[2,0,1]=D[3,0,2]=D[4,1,2]=l
    return H,D

def energy(y,x,cut=3):
    x=x.reshape(-1,3)%1.;m=len(x);H,D=cell(y,m);t=m**(2/3)/(4*np.pi);sh,h=grid(cut);inv=np.linalg.inv(H)
    G=2*np.pi*h@inv;g2=np.sum(G**2,axis=1);ez=np.exp(-t*g2);w=ez*(1+t*g2)/g2**2;dw=-ez*(t*t/g2+2*(1+t*g2)/g2**3)
    z=np.exp(2j*np.pi*x@h.T);S=z.mean(axis=0);ss=abs(S)**2
    val=np.dot(w,ss);gx=(-4*np.pi/m)*((z*S.conj()).imag*w)@h
    GH=-2*np.einsum('i,ij,ik->jk',dw*ss,G,G@inv.T)
    diff=x[:,None,None,:]-x[None,:,None,:]+sh[None,None,:,:];rv=diff@H.T;r=np.linalg.norm(rv,axis=-1);arg=r/(2*np.sqrt(t));er=erfc(arg);kernel=2*np.sqrt(t)*np.exp(-arg**2)-np.sqrt(np.pi)*r*er
    coeff=1/(m*(4*np.pi)**1.5);val+=coeff*kernel.sum()-t*t/2;fac=-np.sqrt(np.pi)*er/np.where(r>0,r,1.)
    gx+=2*coeff*np.einsum('ijk,ijkl->il',fac,rv)@H
    GH+=coeff*np.einsum('ijk,ijkl,ijkm->lm',fac,rv,diff)
    gy=np.einsum('ijk,jk->i',D,GH)
    return float(8*np.pi**2*val),8*np.pi**2*gy,8*np.pi**2*gx

def fun(v,m,cut):
    f,g,h=energy(v[:5],np.r_[np.zeros(3),v[5:]].reshape(m,3),cut)
    return f,np.r_[g,h[1:].ravel()]

def main():
    rng=np.random.default_rng(121307);rows=[];refs={}
    bases={'bcc':np.array([[0,0,0],[.5,.5,.5]]),'fcc':np.array([[0,0,0],[0,.5,.5],[.5,0,.5],[.5,.5,0]]),'a15':np.array([[0,0,0],[.5,.5,.5],[0,.5,.25],[0,.5,.75],[.25,0,.5],[.75,0,.5],[.5,.25,0],[.5,.75,0]])}
    for name,x in bases.items():
        f,g,h=energy(np.zeros(5),x,5);refs[name]={'B':f,'max_gradient':float(max(np.max(abs(g)),np.max(abs(h))))}
    x=rng.random((3,3));x[0]=0;v=np.r_[rng.normal(size=5)*.1,x[1:].ravel()];f,g=fun(v,3,4);h=1e-6;fd=np.array([(fun(v+h*e,3,4)[0]-fun(v-h*e,3,4)[0])/(2*h) for e in np.eye(len(v))]);err=float(max(abs(g-fd)));assert err<2e-7,err
    print('references',refs,'gradient error',err,flush=True)
    for m,num in [(1,4),(2,6),(3,4),(4,5),(6,3),(8,3),(12,2),(16,1)]:
        for k in range(num):
            x=rng.random((m,3));x[0]=0;y=rng.normal(size=5)*.15
            if k==0 and m in (2,4,8):x=bases[{2:'bcc',4:'fcc',8:'a15'}[m]].copy();x[1:]+=rng.normal(size=x[1:].shape)*.03
            v=np.r_[y,x[1:].ravel()];bounds=[(-.5,.5),(-.5,.5),(-.6,.6),(-.6,.6),(-.6,.6)]+[(None,None)]*(3*(m-1))
            opt=minimize(fun,v,args=(m,3),jac=True,method='L-BFGS-B',bounds=bounds,options={'maxiter':160,'ftol':1e-11,'gtol':1e-7})
            f4,g4=fun(opt.x,m,4);f5,g5=fun(opt.x,m,5)
            row={'m':m,'k':k,'B_cut3':float(opt.fun),'B_cut4':f4,'B_cut5':f5,'max_gradient_cut5':float(max(abs(g5))),'iterations':int(opt.nit),'success':bool(opt.success),'parameters':opt.x.tolist()};rows.append(row)
            print(m,k,f5,'difference',f5-refs['bcc']['B'],'grad',row['max_gradient_cut5'],flush=True)
            Path(__file__).with_name('results.json').write_text(json.dumps({'references':refs,'gradient_error':err,'runs':rows},indent=2))
if __name__=='__main__':main()
