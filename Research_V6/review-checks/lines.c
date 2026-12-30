// sum_u F(u)F(su)F(tu) for real even F, grouped by lines through the origin. T: (p+1) x 2h rows, row = F(a, a r) in order of log a mod h, doubled
void lines(int p,int n,const int*ls,const int*lt,const double*T,double f00,double*out){
 int h=(p-1)/2;
 #pragma omp parallel for schedule(dynamic,4)
 for(int k=0;k<n;k++){ double tot=0;
  for(int r=0;r<=p;r++){ const double*x=T+(long)r*2*h,*y=x+ls[k],*z=x+lt[k]; double s=0; for(int i=0;i<h;i++) s+=x[i]*y[i]*z[i]; tot+=s; }
  out[k]=2*tot+f00*f00*f00; }
}
