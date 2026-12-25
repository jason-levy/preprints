exec(open('../b2_script22_constants_fit.py').read())
for x in (1e9,1e10,1e11):
    i=list(X).index(x); print("residual at %.0e: %.3f"%(x,res[i]))
