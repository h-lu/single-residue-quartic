"""Generate the two vector figures from the shear and the rational pencil."""

from math import sqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
import numpy as np


BUILD = Path(__file__).resolve().parent / "build"
INK, BLUE, RED, GREY = "#21272c", "#13547a", "#8b382c", "#59636b"
plt.rcParams.update({
    "font.family": "serif", "font.serif": ["DejaVu Serif"],
    "font.size": 9, "mathtext.fontset": "dejavuserif", "pdf.fonttype": 42,
    "axes.labelcolor": INK, "text.color": INK, "axes.edgecolor": GREY,
    "xtick.color": INK, "ytick.color": INK,
})


def save(fig, name):
    fig.savefig(BUILD / name, metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def frame_free(ax):
    ax.set_aspect("equal")
    ax.axis("off")


def lift_figure():
    fig, axes = plt.subplots(1, 3, figsize=(7, 1.75),
                             gridspec_kw={"width_ratios": [1, 1, 1.28]})
    fig.subplots_adjust(left=.015, right=.985, top=.82, bottom=.07, wspace=.06)
    theta = np.linspace(0, 2*np.pi, 401)
    physical, flat, support = axes
    for ax, title in zip(axes, ["Physical ovals", "Circle coordinate", "Laurent exponents"]):
        ax.set_title(title, fontsize=10, pad=4)
    for radius, style in [(1, "-"), (.65, "--")]:
        x, v = radius*np.cos(theta), radius*np.sin(theta)
        physical.plot(x, x*x+v, style, color=BLUE, lw=1.25)
        flat.plot(x, v, style, color=BLUE, lw=1.25)
    x = np.linspace(0, 1.14, 101)
    physical.plot(x, x*x, color=RED, lw=1.2)
    physical.text(1.10, 1.27, r"$\Sigma$", ha="left", va="bottom", color=RED)
    physical.plot([.65, 1], [.65**2, 1], "o", ms=3, color=RED)
    flat.plot([0, 1.16], [0, 0], color=RED, lw=1.2)
    flat.plot([.65, 1], [0, 0], "o", ms=3, color=RED)
    flat.plot(0, 0, "o", mfc="white", mec=INK, ms=4, zorder=5)
    flat.plot(0, .5, "D", color=INK, ms=3.7)
    flat.text(-.08, -.14, r"$0$", ha="right", va="top")
    flat.text(1.02, .13, r"$\Sigma$", color=RED)
    for ax in (physical, flat):
        frame_free(ax)
        ax.set(xlim=(-1.25, 1.42), ylim=(-1.08, 1.56))
    # All three rows use the same horizontal scale in units of m.
    support.axis("off")
    support.set(xlim=(-1.35, 2.38), ylim=(-.42, 2.6))
    for y, left, right, label in [(2, 0, 2, "input"), (1, -1, 1, "after shift"),
                                   (0, 0, 2, "after clearing")]:
        support.plot([left, right], [y, y], color=BLUE, lw=1.5)
        for value, sign in [(left, 1), (right, -1)]:
            tick = {-1: r"$-m$", 0: r"$0$", 1: r"$m$", 2: r"$2m$"}[value]
            support.plot([value, value], [y-.1, y+.1], color=BLUE, lw=1)
            support.text(value-.07*sign, y-.24, tick, ha="center", va="center")
        support.text((left+right)/2, y+.1, label, ha="center", va="bottom", fontsize=8)
    save(fig, "lift.pdf")


def imaginary_equation(u, height, radii):
    value = 0.
    for j, radius in enumerate(radii, start=1):
        v = radius / height
        b = 1 + v*v
        weight = v / b
        error = (2*(1-v*v)*u*u + u**4) / b**2
        alpha = (-1)**j / 32
        value += (2*u*weight**2 + alpha*weight*(1+u*u/b)) / (1+error)
    return value


def upper_branch(n, heights):
    radii = [16.**(j-n) for j in range(1, n+1)]
    result = []
    for height in heights:
        left, right = -.125, .125
        assert imaginary_equation(left, height, radii) < 0 < imaginary_equation(right, height, radii)
        for _ in range(54):
            mid = (left+right)/2
            if imaginary_equation(mid, height, radii) > 0:
                right = mid
            else:
                left = mid
        u = (left+right)/2
        w = height*(u+1j)
        g = sum((1+(-1)**j/32)*r/(w-r) - (1-(-1)**j/32)*r/(w+r)
                for j, r in enumerate(radii, start=1))
        assert abs(g.imag) < 1.e-12
        result.append(u)
    return np.array(result)


def branch_figure():
    fig, (plane, zoom, profile) = plt.subplots(
        1, 3, figsize=(7, 2.23), gridspec_kw={"width_ratios": [1, 1.16, 1.45]})
    fig.subplots_adjust(left=.015, right=.98, bottom=.22, top=.84, wspace=.32)
    plane.set_title(r"Full arc, $n=2$", fontsize=10)
    frame_free(plane)
    heights = 16.**np.linspace(-1, 0, 241)
    x = heights*upper_branch(2, heights)
    assert np.all(np.hypot(x, heights-2) < 63/32)
    plane.add_patch(Circle((0, 2), 63/32, fill=False, edgecolor=BLUE, linewidth=1.1))
    plane.axhline(0, color=GREY, lw=.6)
    plane.plot([0], [2], "+", color=BLUE, ms=6)
    plane.text(.18, 2.03, r"$2i$", color=BLUE)
    plane.plot(x, heights, color=RED, lw=1.9)
    plane.plot(x, -heights, "--", color=GREY, lw=1.3)
    plane.text(.16, .72, r"$a(t)$", color=RED)
    plane.text(.16, -.94, r"$\overline{a(t)}$", color=GREY)
    poles = [-1, -1/16, 1/16, 1]
    roots = [(-15+sign*sqrt(15**2+4*512*32))/1024 for sign in (-1, 1)]
    plane.plot(poles, [0]*4, "x", color=INK, ms=4, mew=.8)
    plane.plot(roots, [0, 0], "o", mfc="white", mec=INK, ms=3.8, mew=.85)
    plane.text(1.35, -.15, r"$\mathrm{Re}\,w$", fontsize=8, va="top")
    plane.set(xlim=(-2.12, 2.5), ylim=(-1.1, 4.12))

    zoom.set_title(r"Near the real axis, $n=2$", fontsize=9)
    zoom.set_aspect("equal")
    horizontal = np.linspace(-.36, .36, 201)
    for radius, style in [(63/32, "-"), (15/8, "--")]:
        zoom.plot(horizontal, 2-np.sqrt(radius**2-horizontal**2), style, color=BLUE, lw=1)
    zoom.axhline(0, color=GREY, lw=.65)
    zoom.plot(x, heights, color=RED, lw=1.5)
    zoom.plot([0], [.25], "o", color=RED, ms=3)
    zoom.annotate(r"$i/4$", (.014, .25), xytext=(2, 2), textcoords="offset points",
                  color=RED, fontsize=8)
    zoom.plot(poles[1:3], [0, 0], "x", color=INK, ms=4, mew=.8)
    zoom.plot(roots, [0, 0], "o", mfc="white", mec=INK, ms=3.8, mew=.85)
    zoom.set(xlim=(-.36, .36), ylim=(-.055, .36), xticks=[-.25, 0, .25],
             xticklabels=[r"$-1/4$", r"$0$", r"$1/4$"], yticks=[], xlabel=r"$\mathrm{Re}\,w$")
    zoom.spines[["top", "left", "right"]].set_visible(False)
    zoom.tick_params(labelsize=8, length=2)

    n = 4
    position = np.linspace(0, n-1, 361)
    heights = 16.**(position-(n-1))
    profile.plot(position, upper_branch(n, heights), color=RED, lw=1.5)
    nodes = np.arange(n)
    values = upper_branch(n, 16.**(nodes-(n-1)))
    assert np.all(np.abs(values) > 1/96) and np.all(values[:-1]*values[1:] < 0)
    profile.plot(nodes, values, "o", color=RED, ms=4)
    profile.axhline(0, color=GREY, lw=.7)
    for sign in (-1, 1):
        profile.axhline(sign/96, color=GREY, ls=":", lw=.7)
    profile.set(xlim=(-.05, 3.05), ylim=(-.045, .045), xticks=nodes,
                yticks=[-1/96, 0, 1/96], yticklabels=[r"$-1/96$", r"$0$", r"$1/96$"],
                xlabel=r"$\log_{16}(y/r_1)$")
    profile.set_title(r"Angular offset $u(y)$, $n=4$", fontsize=9)
    profile.spines[["top", "right"]].set_visible(False)
    profile.tick_params(labelsize=8, length=2.5)
    save(fig, "branch.pdf")


if __name__ == "__main__":
    BUILD.mkdir(exist_ok=True)
    lift_figure()
    branch_figure()
