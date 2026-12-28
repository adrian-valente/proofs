from pathlib import Path
import math

SPIKES = (1, 2, 3)
X_MAX = 3.6
C = 6 / math.pi**2


def spike_value(m, s):
    return m * max(0.0, 1.0 - m**3 * abs(s - m))


def spike_integral(m, s):
    radius = 1 / m**3
    left = m - radius
    right = m + radius
    if s <= left:
        return 0.0
    if s <= m:
        return 0.5 * m**4 * (s - left) ** 2
    if s < right:
        u = s - m
        return 0.5 / m**2 + m * u - 0.5 * m**4 * u**2
    return 1 / m**2


def f(s):
    return sum(spike_value(m, s) for m in SPIKES)


def sigma(s):
    return C * sum(spike_integral(m, s) for m in SPIKES)


def point(s, value):
    return f"({s:.6f},{value:.6f})"


breakpoints = {0.0, X_MAX}
for m in SPIKES:
    radius = 1 / m**3
    for s in (m - radius, float(m), m + radius):
        if 0 < s < X_MAX:
            breakpoints.add(s)
ordered = sorted(breakpoints)

f_coordinates = " ".join(point(s, f(s)) for s in ordered)

sigma_points = set(ordered)
for left, right in zip(ordered, ordered[1:]):
    for j in range(1, 12):
        sigma_points.add(left + (right - left) * j / 12)
sigma_coordinates = " ".join(point(s, sigma(s)) for s in sorted(sigma_points))

template = r"""\begin{figure}[htbp]
\centering
\footnotesize
\begin{tikzpicture}[x=1.35cm,y=0.8cm,>=stealth]
\draw[->] (0,0) -- (3.78,0) node[right] {$s$};
\draw[->] (0,0) -- (0,3.55) node[above] {$f(s)$};
\foreach \x in {1,2,3} {
  \draw (\x,0.05) -- (\x,-0.05) node[below] {$\x$};
}
\foreach \y in {1,2,3} {
  \draw (0.035,\y) -- (-0.035,\y) node[left] {$\y$};
}
\fill[blue!10] plot coordinates {@F_COORDS@} -- cycle;
\draw[blue!70!black,thick] plot coordinates {@F_COORDS@};
\foreach \x/\y in {1/1,2/2,3/3} {
  \fill[blue!70!black] (\x,\y) circle (1.1pt);
  \node[above] at (\x,\y) {$m=\x$};
}
\node[anchor=west] at (0,3.38) {\textbf{(a)} $\sigma'(s)/c$};
\end{tikzpicture}
\hfill
\begin{tikzpicture}[x=1.35cm,y=3cm,>=stealth]
\draw[->] (0,0) -- (3.78,0) node[right] {$s$};
\draw[->] (0,0) -- (0,1.13) node[above] {$\sigma(s)$};
\foreach \x in {1,2,3} {
  \draw (\x,0.012) -- (\x,-0.012) node[below] {$\x$};
}
\draw (0.035,1) -- (-0.035,1) node[left] {$1$};
\node[below left] at (0,0) {$0$};
\draw[gray,dashed] (0,1) -- (3.6,1);
\draw[red!70!black,thick] plot coordinates {@SIGMA_COORDS@};
\node[anchor=west] at (0,1.075) {\textbf{(b)} Integral};
\node[anchor=east] at (3.55,0.94) {later spikes};
\end{tikzpicture}
\caption{The first three spikes of $f=\sigma'/c$ and their normalized integral
$\sigma(s)=c\int_{-\infty}^{s}f(r)\,\dd r$, where $c=6/\pi^2$. The real input
is $s$, while $m=1,2,\ldots$ indexes the integer spike centers. Peak heights
grow like $m$, but widths shrink like $m^{-3}$; hence each spike has area
$m^{-2}$ and contributes only $c/m^2$ to the rise of $\sigma$. Later spikes
continue this pattern: $\sigma(s)\to1$ as $s\to+\infty$, whereas
$\sigma'(m)=cm\to+\infty$ along the integers $m=1,2,\ldots$.}
\label{fig:bounded-slope}
\end{figure}
"""

output = (
    template.replace("@F_COORDS@", f_coordinates)
    .replace("@SIGMA_COORDS@", sigma_coordinates)
)
Path(__file__).with_name("bounded-slope.tex").write_text(output, encoding="utf-8")
print(f"Wrote {Path(__file__).with_name('bounded-slope.tex')}")
print(f"sigma({X_MAX}) = {sigma(X_MAX):.9f}")
print(f"derivative peaks = {[f(float(m)) for m in SPIKES]}")
print(f"spike areas = {[spike_integral(m, X_MAX) for m in SPIKES]}")
