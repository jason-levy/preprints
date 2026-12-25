"""Draw Figure 1 of the survey "From Gauss reduction to Arthur truncation".

Left: the fundamental domain for SL_2(Z), its cusp and a truncation height.
Right: Gauss-reduced forms [a, 0, c] with 4ac <= X, showing the long columns
at small a and the missing column at a = 0.

Run: python orbit-counting-survey-figure.py   (writes orbit-counting-survey-figure.png)
"""
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10, 4.6))

# Left panel: fundamental domain, truncated at height y = 2.6.
top, cut = 3.4, 2.6
theta = np.linspace(np.pi / 3, 2 * np.pi / 3, 200)
arc_x, arc_y = np.cos(theta), np.sin(theta)
ax1.fill_between(arc_x, arc_y, cut, color="#cfe0f3")
ax1.fill_between([-0.5, 0.5], [cut, cut], [top, top], color="#f6d2c4")
ax1.plot(arc_x, arc_y, "k", lw=1.2)
ax1.plot([-0.5, -0.5], [np.sqrt(3) / 2, top], "k", lw=1.2)
ax1.plot([0.5, 0.5], [np.sqrt(3) / 2, top], "k", lw=1.2)
ax1.plot([-0.5, 0.5], [cut, cut], "--", color="#b03a2e", lw=1.4)
ax1.text(0.56, cut, "cutoff at height $e^{2T}$", va="center", color="#b03a2e")
ax1.text(0, 1.6, "compact part:\nvolume is\na good guess", ha="center", va="center")
ax1.text(0, 3.0, "cusp", ha="center", va="center")
ax1.annotate("", xy=(0, top + 0.25), xytext=(0, 3.15),
             arrowprops=dict(arrowstyle="->"))
ax1.axhline(0, color="gray", lw=0.6)
ax1.set_xlim(-1.1, 1.9)
ax1.set_ylim(0, top + 0.35)
ax1.set_xticks([-0.5, 0, 0.5])
ax1.set_yticks([])
ax1.set_title("Fundamental domain for SL$_2(\\mathbb{Z})$")
for s in ("top", "right", "left"):
    ax1.spines[s].set_visible(False)

# Right panel: reduced forms [a, 0, c], a <= c, 4ac <= X.
X = 160
a_max = int(np.sqrt(X / 4))
for a in range(1, a_max + 1):
    cs = np.arange(a, X // (4 * a) + 1)
    ax2.plot(np.full_like(cs, a), cs, "o", ms=3, color="#1f4e79")
aa = np.linspace(0.25, np.sqrt(X / 4), 300)
ax2.plot(aa, X / (4 * aa), color="gray", lw=1)
ax2.plot(aa, aa, color="gray", lw=1)
ax2.axvspan(0, 0.5, color="#f6d2c4")
ax2.text(1.35, X / 4 - 3, "$a=1$: a column of\nlength about $X/4$",
         va="top")
ax2.text(0.08, 6, "no forms\nwith $a=0$", rotation=90, va="bottom",
         fontsize=9, color="#b03a2e")
ax2.set_xlim(0, a_max + 0.8)
ax2.set_ylim(0, X / 4 + 2)
ax2.set_xlabel("$a$ (small $a$ = high in the cusp)")
ax2.set_ylabel("$c$")
ax2.set_title("Reduced forms $[a,0,c]$ with $4ac\\leq X$")
for s in ("top", "right"):
    ax2.spines[s].set_visible(False)

fig.tight_layout()
fig.savefig("orbit-counting-survey-figure.png", dpi=200)
