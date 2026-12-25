/* usage: enum TYPE Mscale XMAX X_1 ... X_n ; TYPE 1 = two real roots, 2 = positive definite.
   z(f): type 1 root in H, type 2 hyperbolic midpoint of the two roots in H; reduced iff z in the
   half-open fundamental domain; weight 1/(2|Stab_PSL2(Z)(z)|).  With F_i(u) the coefficients of
   f(X+uY,Y) and z=u+iv, |F_i(u)| <= M_i R v^(i-2), R = XMAX^(1/6). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <complex.h>
#include <time.h>
#undef I
typedef long long ll; typedef __int128 L; typedef double complex cplx;
static int TYPE, NX; static double M[5], R, R2, R3x2, XMAX, XS[32], XI[32], XJ[32], acc[32][4];
static ll ncand=0, nsolved=0, nacc=0;
static double bump(double s){ return (s<=-1.0||s>=1.0)?0.0:exp(-1.0/(1.0-s*s)); }
static double Wfun(double i,double j){
  if (getenv("WDEF")) { if (i<=0) return 0.0; double u=j/(2.0*pow(i,1.5));
    return bump((i-0.625)/0.325)*bump((u-1.0)/0.6); }
  if (TYPE==1) return bump((i+0.5)/0.4)*bump(j/1.8);
  return bump((i-0.625)/0.325)*bump(j/0.3); }
static double cubic_maxroot(double a2,double a1,double a0){
  double Q=(a2*a2-3.0*a1)/9.0, Rr=(2.0*a2*a2*a2-9.0*a2*a1+27.0*a0)/54.0, t;
  if (Q>0 && Rr*Rr<Q*Q*Q){ double s=sqrt(Q), th=acos(fmax(-1.0,fmin(1.0,Rr/(s*s*s))));
    double r1=-2*s*cos(th/3)-a2/3, r2=-2*s*cos((th+2*M_PI)/3)-a2/3, r3=-2*s*cos((th-2*M_PI)/3)-a2/3;
    t=fmax(r1,fmax(r2,r3)); }
  else { double A=-copysign(cbrt(fabs(Rr)+sqrt(fmax(0.0,Rr*Rr-Q*Q*Q))),Rr); double B=(A!=0.0)?Q/A:0.0; t=(A+B)-a2/3; }
  for (int k=0;k<4;k++){ double f=((t+a2)*t+a1)*t+a0, df=(3*t+2*a2)*t+a1; if (df!=0) t-=f/df; }
  return t; }
static void polish(int n,const double *co,cplx *z){
  for (int k=0;k<n;k++){ cplx x=z[k];
    for (int it=0;it<3;it++){ cplx f=co[0], df=0; for (int i=1;i<=n;i++){ df=df*x+f; f=f*x+co[i]; }
      if (cabs(df)>0){ cplx dx=f/df; x-=dx; if (cabs(dx)<1e-16*(1+cabs(x))) break; } }
    z[k]=x; } }
static void quartic_roots(double a,double b,double c,double d,double e,cplx *z){   /* Ferrari + Newton polish */
  double B=b/a,C=c/a,D=d/a,E=e/a, p=C-3*B*B/8, q=D-B*C/2+B*B*B/8, r=E-B*D/4+B*B*C/16-3*B*B*B*B/256;
  cplx y[4]; double m=cubic_maxroot(p,p*p/4-r,-q*q/8);
  if (m<=1e-14*(1+fabs(p))){ cplx s=csqrt((cplx)(p*p-4*r)); cplx w1=(-p+s)/2, w2=(-p-s)/2;
    y[0]=csqrt(w1); y[1]=-y[0]; y[2]=csqrt(w2); y[3]=-y[2]; }
  else { double s2=sqrt(2*m), c1=p/2+m+q/(2*s2), c2=p/2+m-q/(2*s2);
    cplx d1=csqrt((cplx)(2*m-4*c1)), d2=csqrt((cplx)(2*m-4*c2));
    y[0]=(s2+d1)/2; y[1]=(s2-d1)/2; y[2]=(-s2+d2)/2; y[3]=(-s2-d2)/2; }
  double co[5]={a,b,c,d,e}; for (int k=0;k<4;k++) z[k]=y[k]-B/4; polish(4,co,z); }
static void cubic_roots(double b,double c,double d,double e,cplx *z){
  double a2=c/b,a1=d/b,a0=e/b,t=cubic_maxroot(a2,a1,a0),p1=a2+t,p0=a1+t*p1; cplx s=csqrt((cplx)(p1*p1-4*p0));
  z[0]=t; z[1]=(-p1+s)/2; z[2]=(-p1-s)/2; double co[4]={b,c,d,e}; polish(3,co,z); }
static double fdw(cplx z){ double u=creal(z),v=cimag(z),eps=1e-9;
  if (v<=0 || u< -0.5-eps || u>=0.5-eps) return 0; double n2=u*u+v*v;
  if (n2<1-eps) return 0; if (fabs(n2-1)<=eps && u>eps) return 0;
  if (fabs(u)<=eps && fabs(v-1)<=eps) return 0.5;
  if (fabs(u+0.5)<=eps && fabs(v-0.8660254037844386)<=eps) return 1.0/3;
  return 1; }
static cplx midpoint(cplx z1,cplx z2){ double x1=creal(z1),y1=cimag(z1),x2=creal(z2),y2=cimag(z2),r1=x1*x1+y1*y1,r2=x2*x2+y2*y2;
  double P0=(r1+1)/(2*y1)+(r2+1)/(2*y2),P1=(r1-1)/(2*y1)+(r2-1)/(2*y2),P2=x1/y1+x2/y2,n=sqrt(P0*P0-P1*P1-P2*P2);
  P0/=n;P1/=n;P2/=n; double y=1.0/(P0-P1); return P2*y+y*_Complex_I; }
static int ratroot(ll a,ll b,ll c,ll d,ll e,double x){ ll A=a<0?-a:a;
  for (ll q=1;q<=A;q++){ if (A%q) continue; double pq=x*(double)q; if (fabs(pq)>1e8) continue; ll p=llround(pq);
    L v=(L)a*p*p*p*p+(L)b*p*p*p*q+(L)c*p*p*q*q+(L)d*p*q*q*q+(L)e*q*q*q*q; if (v==0) return 1; }
  return 0; }
static int quadfac(ll a,ll b,ll c,ll d,ll e,double s,double t){ ll A=a<0?-a:a;
  for (ll a1=1;a1<=A;a1++){ if (A%a1) continue; double Bd=-s*a1,Cd=t*a1; if (fabs(Bd)>1e12||fabs(Cd)>1e12) continue;
    ll B1=llround(Bd),C1=llround(Cd),a2=a/a1,x=b-B1*a2; if (x%a1) continue; ll B2=x/a1,y=c-B1*B2-C1*a2;
    if (y%a1) continue; ll C2=y/a1; if (d==B1*C2+C1*B2 && e==C1*C2) return 1; }
  return 0; }
static int reducible(ll a,ll b,ll c,ll d,ll e,cplx *r,int n){
  if (a==0) return 1; double re[4]; int nr=0,km=0;
  for (int k=0;k<n;k++){ if (fabs(cimag(r[k]))<1e-6*(1+cabs(r[k]))) re[nr++]=creal(r[k]); if (cimag(r[k])>cimag(r[km])) km=k; }
  for (int k=0;k<nr;k++) if (ratroot(a,b,c,d,e,re[k])) return 1;
  double s,t; if (nr==2){ s=re[0]+re[1]; t=re[0]*re[1]; } else { s=2*creal(r[km]); t=creal(r[km])*creal(r[km])+cimag(r[km])*cimag(r[km]); }
  return quadfac(a,b,c,d,e,s,t); }
static void process(ll a,ll b,ll c,ll d,ll e){
  ncand++; ll iv=12*a*e-3*b*d+c*c, jv=72*a*c*e+9*b*c*d-27*a*d*d-27*e*b*b-2*c*c*c;
  double i3=(double)iv*iv*iv, j2=(double)jv*jv; if (fabs(i3)>=XMAX || j2>=4*XMAX) return;
  L D27=4*(L)iv*iv*iv-(L)jv*jv; if (D27==0) return; cplx r[4],z; int n=4;
  if (TYPE==1){ if (D27>0) return; if (a!=0) quartic_roots(a,b,c,d,e,r); else { cubic_roots(b,c,d,e,r); n=3; }
    int k=0; for (int j=1;j<n;j++) if (cimag(r[j])>cimag(r[k])) k=j; z=r[k]; }
  else { if (D27<0 || a<=0) return; ll P=8*a*c-3*b*b;
    L Dq=64*(L)a*a*a*e-16*(L)a*a*c*c+16*(L)a*b*b*c-16*(L)a*a*b*d-3*(L)b*b*b*b; if (P<0 && Dq<0) return;
    quartic_roots(a,b,c,d,e,r); int k1=0; for (int j=1;j<4;j++) if (cimag(r[j])>cimag(r[k1])) k1=j;
    int k2=-1; for (int j=0;j<4;j++) if (j!=k1 && (k2<0||cimag(r[j])>cimag(r[k2]))) k2=j; z=midpoint(r[k1],r[k2]); }
  nsolved++; double w=fdw(z); if (w==0) return; w*=0.5; nacc++;
  int red=reducible(a,b,c,d,e,r,n);
  for (int k=0;k<NX;k++){ if (fabs(i3)<XS[k] && j2<4*XS[k]) acc[k][red]+=w;
    double wv=Wfun((double)iv/XI[k],(double)jv/XJ[k]); if (wv>0) acc[k][2+red]+=w*wv; } }
static void qrange(double a2,double a1,double a0,double *mn,double *mx){
  double v1=a2/4-a1/2+a0,v2=a2/4+a1/2+a0; *mn=fmin(v1,v2); *mx=fmax(v1,v2);
  if (a2!=0){ double u=-a1/(2*a2); if (fabs(u)<=0.5){ double v=(a2*u+a1)*u+a0; *mn=fmin(*mn,v); *mx=fmax(*mx,v);} } }
static void crange(double a3,double a2,double a1,double a0,double *mn,double *mx){
  double us[4]={-0.5,0.5,0,0}; int nu=2;
  if (a3!=0){ double D=4*a2*a2-12*a3*a1; if (D>=0){ double s=sqrt(D); us[nu++]=(-2*a2+s)/(6*a3); us[nu++]=(-2*a2-s)/(6*a3);} }
  else if (a2!=0) us[nu++]=-a1/(2*a2);
  *mn=1e300; *mx=-1e300; for (int i=0;i<nu;i++){ double u=us[i]; if (u<-0.5||u>0.5) continue;
    double v=((a3*u+a2)*u+a1)*u+a0; *mn=fmin(*mn,v); *mx=fmax(*mx,v);} }
int main(int argc,char**argv){
  TYPE=atoi(argv[1]); double ms=atof(argv[2]); XMAX=atof(argv[3]); NX=argc-4;
  for (int k=0;k<NX;k++){ XS[k]=atof(argv[4+k]); XI[k]=cbrt(XS[k]); XJ[k]=sqrt(XS[k]); }
  double M1[5]={1.11,1.11,1.11,1.11,1.11}, M2[5]={0.328,0.56,1.11,0.56,0.328};
  for (int i=0;i<5;i++) M[i]=ms*(TYPE==1?M1[i]:M2[i]);
  R=pow(XMAX,1.0/6)*(1+1e-12); R2=R*R; R3x2=2*R*R*R; double vmin=sqrt(3.0)/2; clock_t t0=clock();
  ll Amax=(ll)floor(M[0]*R/(vmin*vmin));
  for (ll a=-Amax;a<=Amax;a++){ if (a==0 || (TYPE==2 && a<0)) continue;
    double fa=fabs((double)a), vmax=sqrt(M[0]*R/fa); if (vmax<vmin) continue;
    double bw=M[1]*R/vmin; ll bmin=(ll)floor(-2*fa-bw), bmax=(ll)ceil(2*fa+bw);
    for (ll b=bmin;b<=bmax;b++){ double mn,mx; qrange(-6.0*a,-3.0*b,0,&mn,&mx);
      for (ll c=(ll)floor(mn-M[2]*R); c<=(ll)ceil(mx+M[2]*R); c++){ double dn,dx; crange(-4.0*a,-3.0*b,-2.0*c,0,&dn,&dx);
        for (ll d=(ll)floor(dn-M[3]*R*vmax); d<=(ll)ceil(dx+M[3]*R*vmax); d++){
          double lo=-1e300,hi=1e300,base=(double)c*c-3.0*b*d,l1=(-R2-base)/(12.0*a),h1=(R2-base)/(12.0*a),t;
          if (l1>h1){t=l1;l1=h1;h1=t;} lo=fmax(lo,l1); hi=fmin(hi,h1);
          double K=72.0*a*c-27.0*b*b, J0=9.0*b*c*d-27.0*a*d*d-2.0*c*c*c;
          if (K!=0){ double l2=(-R3x2-J0)/K,h2=(R3x2-J0)/K; if (l2>h2){t=l2;l2=h2;h2=t;} lo=fmax(lo,l2); hi=fmin(hi,h2);} else if (fabs(J0)>=R3x2) continue;
          double w4=M[4]*R*vmax*vmax+fabs((double)d)/2+fabs((double)c)/4+fabs((double)b)/8+fa/16; lo=fmax(lo,-w4); hi=fmin(hi,w4);
          if (lo>hi) continue; for (ll e=(ll)ceil(lo-1e-7); e<=(ll)floor(hi+1e-7); e++) process(a,b,c,d,e); } } } }
  if (TYPE==1){ ll Bm=(ll)floor(M[1]*R/vmin);       /* a = 0: forms with the rational root (1:0) */
    for (ll b=-Bm;b<=Bm;b++){ if (b==0) continue; double fb=fabs((double)b), vmax=M[1]*R/fb; if (vmax<vmin) continue;
      for (ll c=(ll)floor(-1.5*fb-M[2]*R); c<=(ll)ceil(1.5*fb+M[2]*R); c++){ double dn,dx,t; qrange(-3.0*b,-2.0*c,0,&dn,&dx);
        double dlo=dn-M[3]*R*vmax, dhi=dx+M[3]*R*vmax, l=((double)c*c-R2)/(3.0*b), h=((double)c*c+R2)/(3.0*b);
        if (l>h){t=l;l=h;h=t;} dlo=fmax(dlo,l); dhi=fmin(dhi,h);
        for (ll d=(ll)ceil(dlo-1e-7); d<=(ll)floor(dhi+1e-7); d++){ double J0=9.0*b*c*d-2.0*c*c*c, K=-27.0*b*b;
          double lo=(-R3x2-J0)/K, hi=(R3x2-J0)/K; if (lo>hi){t=lo;lo=hi;hi=t;}
          double w4=M[4]*R*vmax*vmax+fabs((double)d)/2+fabs((double)c)/4+fb/8; lo=fmax(lo,-w4); hi=fmin(hi,w4); if (lo>hi) continue;
          for (ll e=(ll)ceil(lo-1e-7); e<=(ll)floor(hi+1e-7); e++) process(0,b,c,d,e); } } } }
  fprintf(stderr,"type %d Xmax %.3g Mscale %.2f: cand %lld solved %lld accepted %lld time %.1fs\n",TYPE,XMAX,ms,ncand,nsolved,nacc,(double)(clock()-t0)/CLOCKS_PER_SEC);
  for (int k=0;k<NX;k++) printf("%.10g %.4f %.4f %.8f %.8f\n",XS[k],acc[k][0],acc[k][1],acc[k][2],acc[k][3]);
  return 0; }
