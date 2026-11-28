import numpy as np
from scipy.special import polygamma
from pathlib import Path
import csv

# Normalized Haar measure on T^2; B=sqrt(-Delta), eta=cos(x_1).
# Output-frequency/row cutoff: ||E_{<=L} [B,eta]||_HS^2.
# For each output mode k the two input modes k +/- e1 contribute.
rows=[]
for L in (16,32,64,128,256,512,1024):
    n=np.arange(-L,L+1,dtype=np.float64)
    x=n[:,None]; y=n[None,:]
    r=np.hypot(x,y); mask=r<=L
    d1=np.hypot(x-1,y)-r; d2=np.hypot(x+1,y)-r
    hs2=np.sum((d1[mask]**2+d2[mask]**2)/4)
    assert hs2 >= L/2
    # rank-one F with normalized seam-jump input f=sqrt(2) 1_(0,pi)(x1).
    # positive odd n> L: n=2j+1, j >= floor((L+1)/2)
    j=(L+1)//2
    tail=float(polygamma(1,j+0.5)/np.pi**2)
    rows.append((L,hs2,hs2/L**2,tail,L*tail))
print('L, full HS squared, full / L^2, rank-one tail squared, L * tail squared')
for row in rows: print('%4d %.9f %.9f %.9g %.9f'%row)
print('limiting constants: pi/4 =',np.pi/4, '; 2/pi^2 =',2/np.pi**2)
assert abs(rows[-1][2]-np.pi/4)<0.002
assert abs(rows[-1][4]-2/np.pi**2)<0.002
with open(Path(__file__).with_name('flat_model_results.csv'),'w',newline='') as f:
    w=csv.writer(f); w.writerow(['L','commutator_HS_squared','commutator_over_L_squared','rank_one_tail_squared','L_times_tail_squared']); w.writerows(rows)
