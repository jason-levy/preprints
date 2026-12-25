// g++ -O3 -fopenmp sharp_definite.cpp -o /tmp/def
// /tmp/def 1000 > /tmp/mass.csv   (inclusive maximum I)
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
using i64 = long long;

// Positive definite quartics, reduced by the positive quadratic whose
// square is proportional to det(Hess f)/3 + 4 k f, k the largest
// root of k^3-3Ik-J. At covariant i the form is
// k/8 (x^2+y^2)^2 + Re(D (x+iy)^4), |D|^2=(4I-k^2)/192.
// With covariant u+iv, translate by u and scale by v. Then
// a v^2 <= sqrt(I/12), |b+4au| v <= sqrt(I)/2,
// c+3bu+6au^2 = 3k/2-6av^2. Use |u|<=1/2 and v^2>=3/4.
vector<i64> total(int T){
 vector<i64> mass(T+1);
 double L=sqrt(T);
 #pragma omp parallel
 {
 vector<i64> local(T+1);
 #pragma omp for schedule(dynamic)
 for(int a=1;a<=int(.386*L);a++)
 for(int b=0;b<=2*a+.58*L;b++)
 for(int c=floor((3*b*b-8*a*L)/(8*a));c<=3*L-4.5*a+1.5*b;c++){
   double maxA=8*a*c-3*b*b+8*a*L;
   if(maxA<=0) continue;
   // |B|<=2A for the square A(x^2+B/(2A)xy+...)^2
   for(int d=floor((4*b*c-8*b*L-2*maxA)/(24*a));d<=(4*b*c+2*maxA)/(24*a);d++){
     int base=c*c-3*b*d;
     for(int e=max(1,1-base/(12*a));12*a*e+base<=T;e++){
       i64 I=12*a*e+base;
       i64 J=72LL*a*c*e+9LL*b*c*d-27LL*a*d*d-27LL*e*b*b-2LL*c*c*c;
       if(abs(J)>2*T*L+1 || J*J>=4*I*I*I) continue;
       double k=2*sqrt(I)*cos(acos(clamp(J/(2*I*sqrt(I)),-1.,1.))/3);
       double A=8*a*c-3*b*b+4*k*a, B=24*a*d-4*b*c+4*k*b;
       double tol=1e-7;
       if(A<=0 || abs(B)>2*A+tol) continue;
       double C=(48*a*e+6*b*d-4*c*c+4*k*c-B*B/(4*A))/2;
       if(C<A-tol) continue;
       bool side=abs(B)>=2*A-tol, arc=C<=A+tol;
       // Closed PSL domain. Divide by 2 for GL, reflect b>0.
       local[I]+=(b?2:1)*(side&&arc?1:side||arc?3:6);
     }
   }
 }
 #pragma omp critical
 for(int i=1;i<=T;i++) mass[i]+=local[i];
 }
 return mass;
}

// Reduce the factor of smaller absolute discriminant, then remove
// multiplicities from the content by Mobius inversion (Paper III).
vector<i64> products(int T){
 vector<i64> m(T+1);
 double L=sqrt(T);
 for(int a=1;3*a*a<=L;a++)
 for(int b=0;b<=a;b++)
 for(int c=a;4*a*c-b*b<=L;c++){
   int D=4*a*c-b*b;
   int stab=(a==c && b==a)?6:(a==c && !b)?4:(a==c || !b || b==a)?2:1;
   for(int r=1;r*c<=2*L;r++)
   for(int t=1;r*c+a*t<=2*L;t++)
   for(int s=-int(sqrt(4*r*t));s*s<=4*r*t;s++){
     int E=4*r*t-s*s, x=2*(r*c+a*t)-b*s;
     int I=(x*x+3*D*E)/4;
     if(E>=D && x*x>D*E && I<=T) m[I]+=(D==E?12:24)/stab;
   }
 }
 for(int i=1;i<=T;i++)
   for(int j=2;i*j*j<=T;j++) m[i*j*j]-=m[i];
 for(auto &v:m) v/=2;
 return m;
}
int main(int argc,char** argv){
 int T=argc==2?atoi(argv[1]):1000;
 if(T<1 || T>100000) return 1;
 auto m=total(T),q=products(T);
 puts("I,total12,red12");
 for(int i=1;i<=T;i++) printf("%d,%lld,%lld\n",i,m[i],q[i]);
}
