"""Numerical checks for the Chapter 6 problems of Law, Combustion Physics (solution manual).

Run with `python3 scripts/check_ch06.py`. The Lean files prove the exact relations; this script
evaluates the transcendental numbers (exponentials and logarithms) that the manual quotes.
"""
import math

R = 1.987          # cal/(mol K)
W1, Wair = 18.0, 29.0

def X_cc(Ts, p_atm, qv=540.0, Tb=373.0):
    """Clausius-Clapeyron mole fraction, Eq. (6.3.20), with p_n = 1 atm."""
    return (1.0 / p_atm) * math.exp(qv * W1 / R * (1.0 / Tb - 1.0 / Ts))

def Y_from_X(X):
    return W1 * X / (W1 * X + Wair * (1.0 - X))

def wet_bulb(p_atm, Tinf=372.0, cp=0.3, qv=540.0, Yinf=0.0):
    """Solve B_m(Ts) = B_h(Ts), Eq. (6.S.14.1), by bisection."""
    def g(Ts):
        Y = Y_from_X(X_cc(Ts, p_atm))
        return (Y - Yinf) / (1 - Y) - cp * (Tinf - Ts) / qv
    lo, hi = 250.0, Tinf
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if g(lo) * g(mid) <= 0:
            hi = mid
        else:
            lo = mid
    Ts = 0.5 * (lo + hi)
    Bh = cp * (Tinf - Ts) / qv
    return Ts, X_cc(Ts, p_atm), Y_from_X(X_cc(Ts, p_atm)), Bh, math.log(1 + Bh)

print("Problem 6.14")
for p in (1.0, 5.0):
    Ts, X, Y, B, m = wet_bulb(p)
    print(f"  p = {p:.0f} atm: Ts = {Ts:.1f} K, X1s = {X:.4f}, Y1s = {Y:.4f}, B = {B:.4f}, m~ = {m:.4f}")
print("  manual: 1 atm Ts = 305.8 K, m~ = 0.0361; 5 atm Ts = 330 K, m~ = 0.0230")
Tb5 = 1.0 / (1.0 / 373.0 - R / (540.0 * W1) * math.log(5.0))
print(f"  boiling point at 5 atm = {Tb5:.1f} K (manual 425.2 K)")

print("Problem 6.15")
Bh = 0.3 * (1500 - 370) / 70
K = 2 * 1e-3 * 1.0 / 0.8 * math.log(1 + Bh)     # rho*D = 1e-3 g/(cm s), rho_l = 0.8 g/cm^3
for tau, label in ((0.06, "intake + compression = 1 revolution"), (0.03, "manual's value")):
    r0 = math.sqrt(K * tau)
    print(f"  tau = {tau} s ({label}): r_s,o = {r0:.4f} cm = {r0*1e4:.0f} um")
print(f"  B_h,v = {Bh:.4f}, K_v = {K:.4e} cm^2/s")

print("Problem 6.18 (exact vs linearized leakage correction)")
for z in (0.01, 0.05, 0.1):
    print(f"  Y_O,s/q_v = {z}: ln(1+z) = {math.log1p(z):.5f} vs z = {z}")
