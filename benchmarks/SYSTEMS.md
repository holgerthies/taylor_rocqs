# Test systems

The initial value problems of the benchmarks, sorted by the problem as in [RESULTS.md](reference/RESULTS.md).
They are defined in [testsystems.v](../theories/examples/testsystems.v), where equations that are not
polynomial are rewritten with additional variables. The numbers in brackets are the [references](#references);
problems without one are textbook examples. ARCH-COMP and Lin and Stadtherr consider sets of
initial values or parameters; here a single point of these sets is used, the centre if nothing else is said.

### Bessel equation

- **E1** [1]: $\ddot y = -\dfrac{\dot y}{t+1} - \left(1 - \dfrac{1}{4(t+1)^2}\right) y$, with $y(0) = 0.6713967071418030$, $\dot y(0) = 0.09540051444747446$

### Collision with the sun

- **COLLISION**: $\ddot x = -\dfrac{1}{x^2}$, with $x(0) = 1$, $\dot x(0) = 0$; the body reaches $x = 0$ at $\pi/\sqrt8 \approx 1.11072$

### Complex linear system

- **CLIN**: $\dot x = i y$, $\dot y = (i - \tfrac14) x$, with $x(0) = 1$, $y(0) = \tfrac{i}{2}$

### Cooperating populations

- **COOP**: $\dot x = x(y-1)$, $\dot y = y(x-1)$, with $(x,y)(0) = (1,2)$; blow-up at about $1.18139$

### Cubic decay

- **A2** [1]: $\dot y = -\tfrac12 y^3$, with $y(0) = 1$

### Curve on a torus

- **B4** [1]: $\dot x = -y - \dfrac{xz}{\sqrt{x^2+y^2}}$, $\dot y = x - \dfrac{yz}{\sqrt{x^2+y^2}}$, $\dot z = \dfrac{x}{\sqrt{x^2+y^2}}$, with $(x,y,z)(0) = (3,0,0)$

### Duffing equation

- **E3** [1]: $\ddot y = \tfrac16 y^3 - y + 2\sin(2.78535\,t)$, with $y(0) = 0$, $\dot y(0) = 0$

### Exponential function

- **EXP**: $\dot y = y$, with $y(0) = 1$
- **DECAY** [2]: $\dot y = -5y$, with $y(0) = 1$
- **A1** [1]: $\dot y = -y$, with $y(0) = 1$

### Falling body

- **E4** [1]: $\ddot y = 0.032 - 0.4\,\dot y^2$, with $y(0) = 30$, $\dot y(0) = 0$

### Growth with rate cos t

- **A3** [1]: $\dot y = y \cos t$, with $y(0) = 1$

### Heat equation

$\dot y_1 = -2y_1 + y_2$, $\dot y_i = y_{i-1} - 2y_i + y_{i+1}$ for $1 < i < n$, $\dot y_n = y_{n-1} - 2y_n$, with $y(0) = (1, 0, \dots, 0)$

- **C3** [1]: $n = 10$
- **C4** [1]: $n = 51$

### Heat equation with source

- **HEATBLOW**: $u_t = u_{xx} + u^2$ with 9 points in space, that is, $\dot u_i = u_{i-1} - 2u_i + u_{i+1} + u_i^2$ for $1 \le i \le 9$ with $u_0 = u_{10} = 0$, and $u_i(0) = \tfrac{i(10-i)}{25}$; blow-up at about $1.07739$

### Interacting waves, three

- **WAVES**: $\dot x = yz$, $\dot y = xz$, $\dot z = xy$, with $(x,y,z)(0) = (1,2,3)$; blow-up at about $0.50864$

### Laub-Loomis model

- **LAUB** [4, 5]: with $x(0) = (1.2,\ 1.05,\ 1.5,\ 2.4,\ 1,\ 0.1,\ 0.45)$ and

```math
\begin{aligned}
\dot x_1 &= 1.4x_3 - 0.9x_1, & \dot x_2 &= 2.5x_5 - 1.5x_2, & \dot x_3 &= 0.6x_7 - 0.8x_2x_3, & \dot x_4 &= 2 - 1.3x_3x_4,\\
\dot x_5 &= 0.7x_1 - x_4x_5, & \dot x_6 &= 0.3x_1 - 3.1x_6, & \dot x_7 &= 1.8x_6 - 1.5x_2x_7
\end{aligned}
```

### Linear chemical reaction

- **B2** [1]: $\dot x = -x + y$, $\dot y = x - 2y + z$, $\dot z = y - z$, with $(x,y,z)(0) = (2,0,1)$

### Linear oscillator

- **OSC**: $\dot x = y$, $\dot y = -x$, with $(x,y)(0) = (0,1)$
- **ROT**: $\dot y = i y$, with $y(0) = 1$

### Logistic equation

- **LOGISTIC** [2]: $\dot y = 4.95\,y(1-y)$, with $y(0) = 0.5$
- **A4** [1]: $\dot y = \tfrac{y}{4}\left(1 - \tfrac{y}{20}\right)$, with $y(0) = 1$

### Lorenz system

$\dot x = 10(y-x)$, $\dot y = x(28-z) - y$, $\dot z = xy - \tfrac83 z$

- **LORENZ** [3]: $(x,y,z)(0) = (15,15,36)$
- **LORENZ1**: $(x,y,z)(0) = (1,1,1)$
- **LORENZ2** [2]: $(x,y,z)(0) = (10,10,10)$
- **BUTTERFLY** [3]: LORENZ with $z - 27$ as variable instead of $z$

### Lotka-Volterra system

- **LV** [2]: $\dot x = 3x(1-y)$, $\dot y = y(x-1)$, with $(x,y)(0) = (1.2, 1.1)$
- **LOVO** [5, 6]: $\dot x = 3x - 3xy$, $\dot y = xy - y$, with $(x,y)(0) = (1.3, 1)$, without the guard of the original problem
- **B1** [1]: $\dot x = 2(x - xy)$, $\dot y = -(y - xy)$, with $(x,y)(0) = (1,3)$

### Constants

Each constant is $y(1)$.

- **e**: $\dot y = y$, with $y(0) = 1$
- **pi**: $\dot y = \dfrac{4}{1+t^2}$, with $y(0) = 0$
- **i^i** $= e^{-\pi/2}$: $\dot y = -\dfrac{2y}{1+t^2}$, with $y(0) = 1$
- **ln(2)**: $\dot y = \dfrac{1}{1+t}$, with $y(0) = 0$
- **sqrt(2)**: $\dot y = \dfrac{y}{2(1+t)}$, with $y(0) = 1$
- **Omega**, the solution of $x e^x = 1$: $\dot y = \dfrac{e^{-y}}{1+y}$, with $y(0) = 0$
- **Catalan** $= 1 - \tfrac{1}{3^2} + \tfrac{1}{5^2} - \dots$: $\dot y = \dfrac{4\ln(1+t) - \ln(1+t^2)}{1+t^2}$, with $y(0) = 0$

### Nonlinear chemical reaction

- **B3** [1]: $\dot x = -x$, $\dot y = x - y^2$, $\dot z = y^2$, with $(x,y,z)(0) = (1,0,0)$

### Painleve equation, first

- **PAINLEVE**: $\ddot y = 6y^2 + t$, with $y(0) = 0$, $\dot y(0) = 0$; blow-up at about $2.61557$

### Planets, five

- **C5** [1]: the motion of the five outer planets around the sun, with positions $x_j \in \mathbb{R}^3$, $r_j = |x_j|$ and $d_{jk} = |x_j - x_k|$:

```math
\ddot x_j = k_2\left(-(m_0+m_j)\frac{x_j}{r_j^3} + \sum_{k\neq j} m_k\left(\frac{x_k-x_j}{d_{jk}^3} - \frac{x_k}{r_k^3}\right)\right), \qquad j = 1,\dots,5
```

with $k_2 = 2.95912208286$, $m_0 = 1.00000597682$ and

| $j$ | $m_j$ | $x_j(0)$ | $\dot x_j(0)$ |
|---|---|---|---|
| 1 (Jupiter) | 0.000954786104043 | 3.42947415189, 3.35386959711, 1.35494901715 | -0.557160570446, 0.505696783289, 0.230578543901 |
| 2 (Saturn) | 0.000285583733151 | 6.64145542550, 5.97156957878, 2.18231499728 | -0.415570776342, 0.365682722812, 0.169143213293 |
| 3 (Uranus) | 0.0000437273164546 | 11.2630437207, 14.6952576794, 6.27960525067 | -0.325325669158, 0.189706021964, 0.0877265322780 |
| 4 (Neptune) | 0.0000517759138449 | -30.1552268759, 1.65699966404, 1.43785752721 | -0.0240476254170, -0.287659532608, -0.117219543175 |
| 5 (Pluto) | 0.00000277777777778 | -21.1238353380, 28.4465098142, 15.3882659679 | -0.176860753121, -0.216393453025, -0.0148647893090 |

### Pursuit curve

- **E5** [1]: $\ddot y = \dfrac{\sqrt{1 + \dot y^2}}{25 - t}$, with $y(0) = 0$, $\dot y(0) = 0$

### Quadratic decay

- **SQUARE** [2]: $\dot y = -5y^2$, with $y(0) = 1$

### Quadrotor

- **QUAD** [4, 5]: a quadrotor with position $(x,y,z)$, velocity $(u,v,w)$, roll, pitch and yaw angles $\phi,\theta,\psi$ and angular rates $(p,q,r)$, and with a controller that lifts it to height 1. All initial values are $0$.

```math
\begin{aligned}
\dot x &= \cos\theta\cos\psi\,u + (\sin\phi\sin\theta\cos\psi - \cos\phi\sin\psi)\,v + (\cos\phi\sin\theta\cos\psi + \sin\phi\sin\psi)\,w\\
\dot y &= \cos\theta\sin\psi\,u + (\sin\phi\sin\theta\sin\psi + \cos\phi\cos\psi)\,v + (\cos\phi\sin\theta\sin\psi - \sin\phi\cos\psi)\,w\\
\dot z &= \sin\theta\,u - \sin\phi\cos\theta\,v - \cos\phi\cos\theta\,w\\
\dot u &= rv - qw - g\sin\theta\\
\dot v &= pw - ru + g\cos\theta\sin\phi\\
\dot w &= qu - pv + g\cos\theta\cos\phi - g + \tfrac{50}{7}(z-1) - \tfrac{15}{7}w\\
\dot\phi &= p + (\sin\phi\,q + \cos\phi\,r)\tan\theta\\
\dot\theta &= \cos\phi\,q - \sin\phi\,r\\
\dot\psi &= (\sin\phi\,q + \cos\phi\,r)/\cos\theta\\
\dot p &= -\tfrac{25}{27}qr - \tfrac{500}{27}(\phi + p)\\
\dot q &= \tfrac{25}{27}pr - \tfrac{500}{27}(\theta + q)\\
\dot r &= 0
\end{aligned}
\qquad g = 9.81
```

- **QUAD2**: the same with $(p,q,r)(0) = (1,1,1)$, so that the quadrotor also turns

### Radioactive decay chain

- **C1** [1]: $\dot y_1 = -y_1$, $\dot y_i = y_{i-1} - y_i$ for $1 < i < 10$, $\dot y_{10} = y_9$, with $y(0) = (1,0,\dots,0)$
- **C2** [1]: $\dot y_1 = -y_1$, $\dot y_i = (i-1)y_{i-1} - i\,y_i$ for $1 < i < 10$, $\dot y_{10} = 9y_9$, with $y(0) = (1,0,\dots,0)$

### Riccati equation

- **y'=t^2+y^2**: $\dot y = t^2 + y^2$, with $y(0) = 0$, whose solution exists until about $2.00315$

### Rigid body

- **B5** [1]: $\dot x = yz$, $\dot y = -xz$, $\dot z = -0.51\,xy$, with $(x,y,z)(0) = (0,1,1)$

### Robertson reaction

$\dot x = -0.4x + \beta yz$, $\dot y = 0.4x - \beta yz - \gamma y^2$, $\dot z = \gamma y^2$, with $(x,y,z)(0) = (1,0,0)$

- **ROBE** [5, 6]: $\beta = 10^2$, $\gamma = 10^3$
- **ROBE2** [5, 6]: $\beta = 10^3$, $\gamma = 10^5$
- **ROBE3** [5, 6]: $\beta = 10^3$, $\gamma = 10^7$

### Spiral curve

- **A5** [1]: $\dot y = \dfrac{y-t}{y+t}$, with $y(0) = 4$

### Tangent

- **RIC**: $\dot y = 1 + y^2$, with $y(0) = 0$ and solution $\tan t$, which exists until $\pi/2$

### Three bodies, figure eight

- **FIGURE8** [7]: three bodies of mass 1 in the plane, which follow each other on a curve in the form of an eight:

```math
\ddot r_i = \sum_{j \neq i} \frac{r_j - r_i}{|r_j - r_i|^3}, \qquad i = 1,2,3
```

with $r_1(0) = \left(\tfrac{24619311}{25380689}, -\tfrac{6170000}{25380689}\right) \approx (0.970002, -0.243098)$, $r_2(0) = -r_1(0)$, $r_3(0) = 0$,
$\dot r_1(0) = \dot r_2(0) = -\tfrac12\dot r_3(0)$ and $\dot r_3(0) = \left(-0.9324, -\tfrac{12971}{15000}\right)$.
The differences of the positions are used as variables. The initial values are close to those in [7].

### Two-body orbit

$\ddot x = -\dfrac{x}{r^3}$, $\ddot y = -\dfrac{y}{r^3}$ for $r = \sqrt{x^2+y^2}$, with $(x,y)(0) = (1-e, 0)$ and $(\dot x, \dot y)(0) = \left(0, \sqrt{\tfrac{1+e}{1-e}}\right)$

- **D1**, **D2**, **D3**, **D4**, **D5** [1]: $e = 0.1$, $0.3$, $0.5$, $0.7$, $0.9$

### Van der Pol oscillator

$\dot x = y$, $\dot y = \mu(1-x^2)y - x$

- **VDP**: $\mu = 0.5$, $(x,y)(0) = (0, 0.1)$
- **VDP2** [4]: $\mu = 1$, $(x,y)(0) = (1.4, 2.4)$
- **VDP3** [4]: $\mu = 2$, $(x,y)(0) = (1.7, 2.4)$
- **VDP10**: $\mu = 10$, $(x,y)(0) = (2, 0)$; the solution is stiff
- **E2** [1]: $\mu = 1$, $(x,y)(0) = (2, 0)$
- **VDPBACK**: $\mu = 1$, $(x,y)(0) = (2, 2)$, backwards in time, so with $\dot x = -y$, $\dot y = x - (1-x^2)y$; blow-up at about $1.73011$

### Van der Pol oscillators, coupled

$\dot x_1 = y_1$, $\dot y_1 = \mu(1-x_1^2)y_1 + b(x_2-x_1) - x_1$, $\dot x_2 = y_2$, $\dot y_2 = \mu(1-x_2^2)y_2 - b(x_2-x_1) - x_2$

- **CVDP1** [5]: $\mu = 1$, $b = 1$, $(x_1,y_1,x_2,y_2)(0) = (1.4, 2.4, 1.4, 2.4)$
- **CVDP2** [5]: $\mu = 2$, $b = 1$, $(x_1,y_1,x_2,y_2)(0) = (1.7, 2.4, 1.7, 2.4)$
- **CVDP3** [6]: $\mu = 1$, $b = 3$, $(x_1,y_1,x_2,y_2)(0) = (1.25, 2.35, 1.55, 2.45)$, a corner of the initial set, as the two oscillators are equal from the centre

## References

1. T. E. Hull, W. H. Enright, B. M. Fellen, A. E. Sedgwick. *Comparing Numerical Methods for Ordinary Differential Equations.* SIAM Journal on Numerical Analysis 9(4), 603-637, 1972. [doi:10.1137/0709052](https://doi.org/10.1137/0709052). The test set DETEST; A1 to E5 are its names.
2. Y. Lin, M. A. Stadtherr. *Validated Solutions of Initial Value Problems for Parametric ODEs.* Applied Numerical Mathematics 57(10), 1145-1162, 2007. [doi:10.1016/j.apnum.2006.10.006](https://doi.org/10.1016/j.apnum.2006.10.006)
3. N. S. Nedialkov. *Interval Tools for ODEs and DAEs.* 12th GAMM-IMACS International Symposium on Scientific Computing, Computer Arithmetic and Validated Numerics (SCAN 2006), IEEE, 2006.
4. F. Immler et al. *ARCH-COMP19 Category Report: Continuous and Hybrid Systems with Nonlinear Dynamics.* EPiC Series in Computing 61, 41-61, 2019. [doi:10.29007/m75b](https://doi.org/10.29007/m75b)
5. L. Geretti et al. *ARCH-COMP21 Category Report: Continuous and Hybrid Systems with Nonlinear Dynamics.* EPiC Series in Computing 80, 32-54, 2021. [doi:10.29007/2jw8](https://doi.org/10.29007/2jw8)
6. L. Geretti et al. *ARCH-COMP25 Category Report: Continuous and Hybrid Systems with Nonlinear Dynamics.* EPiC Series in Computing 108, 39-70, 2025.
7. A. Chenciner, R. Montgomery. *A Remarkable Periodic Solution of the Three-Body Problem in the Case of Equal Masses.* Annals of Mathematics 152(3), 881-901, 2000. [doi:10.2307/2661357](https://doi.org/10.2307/2661357)
