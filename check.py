"""Certify the local degree-24 field and its one attracting return on the bracket.

The all-degree theorem is proved in the paper. Additional symbolic checks
exercise the examples and degree arithmetic used in that proof.
"""

from functools import cache

import flint as fl
import sympy as sp


X, Y, v, t, h, u = sp.symbols("X Y v t h u", real=True)
z, w = sp.symbols("z w")
I = sp.I
R = sp.Rational(15, 8)
ETA = sp.Rational(1, 2**200)
WIDTH = sp.Rational(1, 2**68)
BAND, SHEAR, POWER, DEGREE = 6, 2, 9, 24


@cache
def lift_x(exponent):
    """Reduce X**exponent on the unit oval, keeping its flat degree."""
    if exponent < 2 * SHEAR:
        return X**exponent
    low = exponent - 2 * SHEAR
    return sp.expand(2 * Y * lift_x(exponent - SHEAR)
                     - Y**2 * lift_x(low) - lift_x(low + 2) + lift_x(low))


@cache
def lift_mode(frequency):
    sign = 1 if frequency >= 0 else -1
    mode = (X + sign * I * v)**abs(frequency)
    linear = sp.rem(mode, v**2 + X**2 - 1, v)
    lift = sum(coef * lift_x(i) * (Y - X**SHEAR)**j
               for (i, j), coef in sp.Poly(linear, X, v).terms())
    return sp.expand(lift)


def lift_shifted(polynomial):
    return sp.expand(sum(coef * lift_mode(k - BAND)
                         for (k,), coef in sp.Poly(polynomial, z).terms()))


def clear_on_fiber(lift, clearing_power=BAND):
    """Multiply the fiber restriction by z**clearing_power, with z=X+i*v."""
    flat = sp.Poly(lift.subs(Y, X**SHEAR + v), X, v)
    assert flat.total_degree() <= clearing_power
    terms = []
    for (i, j), coef in flat.terms():
        terms.append(coef * z**(clearing_power-i-j) * (z**2+h)**i * (z**2-h)**j
                     / (2**(i+j) * I**j))
    return sp.Poly(sum(terms), z, h, t).as_expr()


def build_example():
    r = sp.Rational(1, 16)
    a = -(w**2-r**2)*(w**2-1)
    b = (2*r**2-r*w/16)*(w**2-1) + (2+w/16)*(w**2-r**2)
    pencil = a - t*b
    radii = (r, sp.S.One)
    g = sum((1+sp.Rational((-1)**j, 32))*radius/(w-radius)
            - (1-sp.Rational((-1)**j, 32))*radius/(w+radius)
            for j, radius in enumerate(radii, start=1))
    assert sp.cancel(pencil - a*(1+t*g)) == 0
    midpoint = -(16*w**2+1)*(512*w**2+15*w-32)/8192
    assert sp.expand(pencil.subs(t, sp.S.Half) - midpoint) == 0
    assert sp.discriminant(512*w**2 + 15*w - 32, w) > 0
    reference = {w: I/4, t: sp.S.Half}
    root_rate = -sp.diff(pencil, t)/sp.diff(pencil, w)
    limiting_slope = sp.re((POWER*w**(POWER-1)*root_rate).subs(reference))
    assert limiting_slope == -sp.Rational(39015, 2154856448)
    coordinate = 2*I + R*z
    den = pencil.subs(w, coordinate)
    num = (R*w**POWER*sp.diff(pencil, w)).subs(w, coordinate)

    fiber = []
    physical_polynomials = []
    energy = X**2 + (Y - X**SHEAR)**2
    for trace in (den, num):
        lifted = lift_shifted(trace)
        physical = sp.Poly(lifted.subs(t, (energy-1)/ETA), X, Y)
        physical_polynomials.append(physical)
        cleared = clear_on_fiber(lifted)
        assert sp.expand(cleared.subs(h, 1) - trace) == 0
        at_eta = cleared.subs(h, 1+ETA*t).subs(t, sp.S.Half+u)
        fiber.append(sp.Poly(at_eta, z, u))

    s_degree, t_degree = (poly.total_degree() for poly in physical_polynomials)
    assert (s_degree, t_degree) == (10, 10)
    assert s_degree <= 3*SHEAR + BAND//SHEAR + 2*SHEAR
    assert t_degree <= 3*SHEAR + BAND//SHEAR + 2*SHEAR
    assert max(2*s_degree + 2*SHEAR-1, s_degree+t_degree+SHEAR-1) < DEGREE
    assert t_degree + SHEAR-1 <= DEGREE
    assert all(poly.degree(z) <= 2*BAND for poly in fiber)
    assert fiber[0].degree(z) == 10
    print(f"Exact unit traces and flat bandwidth {BAND} verified. "
          f"Physical degrees S={s_degree}, T={t_degree}, padded field D={DEGREE}.")
    check_physical_residue(energy, physical_polynomials, fiber)
    return fiber, den.subs(t, sp.S.Half)


def check_physical_residue(energy, physical_polynomials, fiber):
    """Compare the physical Jacobian ratio U/V with A/B_z at finite eta."""
    physical_s, physical_t = (poly.as_expr() for poly in physical_polynomials)
    coordinate = X + I*(Y-X**SHEAR)
    h_x, h_y = sp.diff(energy, X), sp.diff(energy, Y)
    physical_u = physical_t * (sp.diff(coordinate, X)*h_y - sp.diff(coordinate, Y)*h_x)
    physical_v = sp.diff(physical_s, X)*h_y - sp.diff(physical_s, Y)*h_x
    den, num = (poly.as_expr() for poly in fiber)
    clearing_power = BAND+3  # the energy input adds two flat degrees, dZ adds at most one
    extra_power = z**(clearing_power-BAND)
    expected_u = -2*I*z * extra_power * num
    expected_v = -2*I * extra_power * (z*sp.diff(den, z) - BAND*den)
    for physical, expected in ((physical_u, expected_u), (physical_v, expected_v)):
        restricted = clear_on_fiber(physical, clearing_power).subs(h, 1+ETA*(sp.S.Half+u))
        assert sp.Poly(restricted - expected, z, u).is_zero
    print("Finite physical Jacobians U and V checked identically in z,t; "
          "at the marked pole U/V = A/B_z.")


def disk_bound(polynomial, input_radius):
    """Coefficient majorant on |z| <= 9/8 and |u| <= input_radius."""
    return sum((abs(sp.re(coef)) + abs(sp.im(coef))) * sp.Rational(9, 8)**i * input_radius**j
               for (i, j), coef in polynomial.terms())


def prove_one_enclosed(den, base):
    """A uniform Rouche test on the actual circles |z|=sqrt(1+eta*t)."""
    assert WIDTH < sp.S.Half
    h_min = 1 + ETA*(sp.S.Half-WIDTH)
    h_max = 1 + ETA*(sp.S.Half+WIDTH)
    assert 1 < h_min <= h_max and R**2*h_max < sp.Rational(19, 10)**2
    assert R - sp.Rational(7, 4) > sp.Rational(1, 10)
    assert h_max < sp.Rational(9, 8)**2
    # In the w-plane the midpoint roots are i/4, -i/4 and two real roots.
    # Each has radial distance from the moving circle greater than 1/10.
    # The pencil at the midpoint has leading coefficient -1.
    difference = den - sp.Poly(base, z, u)
    error = disk_bound(difference, WIDTH)
    assert error < sp.Rational(1, 10**4)
    assert abs(base.subs(z, 0)) > 1
    print("Entire bracket: denominator differs from the midpoint pencil by < 10^-4 "
          "on the disk; one enclosed zero, no pole at the chart origin.")


def rational(q):
    return fl.fmpq(int(q.p), int(q.q))


def complex_ball(coef):
    return fl.acb(rational(sp.re(coef)), rational(sp.im(coef)))


def coefficient_polynomials(poly):
    """Coefficients in z, each represented as an Arb polynomial in the input u."""
    result = []
    for i in range(poly.degree(z)+1):
        result.append(fl.acb_poly([complex_ball(poly.nth(i, j))
                                   for j in range(poly.degree(u)+1)]))
    return result


def at_input(coefficients, value):
    return fl.acb_poly([entry(value) for entry in coefficients])


def marked_root(den, middle, half_width, radius):
    point_fiber = at_input(den, middle)
    center = fl.acb(0, fl.fmpq(-14, 15))
    for _ in range(8):
        center = (center - point_fiber(center)/point_fiber.derivative()(center)).mid()
    inputs = fl.arb(middle, half_width)
    whole_fiber = at_input(den, inputs)
    local = whole_fiber(fl.acb_poly([center, 1])).coeffs()
    error = abs(local[0]) + sum(abs(c)*radius**k for k, c in enumerate(local) if k >= 2)
    assert error < abs(local[1])*radius
    assert abs(center)+radius < 1 and abs(center) > radius
    box = fl.acb(fl.arb(center.real, radius), fl.arb(center.imag, radius))
    return inputs, box


def prove_crossing(den, num):
    fl.ctx.prec = 420
    den_u = coefficient_polynomials(den.diff(u))
    num_u = coefficient_polynomials(num.diff(u))
    den = coefficient_polynomials(den)
    num = coefficient_polynomials(num)
    width = rational(WIDTH)

    for middle, sign in ((-width, 1), (width, -1)):
        inputs, root = marked_root(den, middle, 0, fl.fmpq(1, 2**140))
        den_z = at_input(den, inputs).derivative()(root)
        residue = at_input(num, inputs)(root)/den_z
        assert sign*residue.real > fl.fmpq(1, 2**86)
    inputs, root = marked_root(den, 0, width, fl.fmpq(1, 2**50))
    den_z = at_input(den, inputs).derivative()
    den_input = at_input(den_u, inputs)
    num_value = at_input(num, inputs)
    pole_derivative = -den_input(root)/den_z(root)
    residue = num_value(root)/den_z(root)
    numerator_rate = at_input(num_u, inputs)(root) + num_value.derivative()(root)*pole_derivative
    denominator_rate = den_input.derivative()(root) + den_z.derivative()(root)*pole_derivative
    residue_derivative = (numerator_rate - residue*denominator_rate) / den_z(root)
    assert abs(den_z(root)) > 0 and abs(residue) > 0
    assert -fl.fmpq(1, 40000) < residue_derivative.real < -fl.fmpq(1, 100000)
    print("Finite eta=2^-200: Re(residue) positive on the left, negative on the right; "
          "-1/40000 < d Re(residue)/dt < -1/100000 on the whole bracket.")


def prove_finite_return(den, num, base):
    """Validate the analytic ODE and Cauchy bounds in Section 6 of the paper."""
    transverse_radius = sp.Rational(1, 2**32)
    parameter_radius = sp.Rational(1, 2**180)
    scaled_parameter = sp.Rational(1, 2**550)
    assert ETA*scaled_parameter == sp.Rational(1, 2**750)
    assert sp.S.Half + transverse_radius < 1
    # For complex t, 1-eta < |h| < 1+eta. Distances to all four roots
    # of the same midpoint pencil are still greater than 1/10.
    assert R**2*(1-ETA) > sp.Rational(37, 20)**2
    assert R**2*(1+ETA) < sp.Rational(19, 10)**2
    assert sp.Rational(7, 8)**2 < 1-ETA and 1+ETA < sp.Rational(9, 8)**2
    error = disk_bound(den - sp.Poly(base, z, u), transverse_radius)
    assert (sp.Rational(1, 10000)-error)/sp.Rational(9, 8)**BAND > sp.Rational(1, 2**20)
    for poly in (den, num):
        assert disk_bound(poly, transverse_radius)/sp.Rational(7, 8)**BAND < 2**40

    # On real angles the complex extensions of both conjugate factors
    # have the same bounds. |Z|, |Z^#|, |X|, |v|, |1/(2h)| are at most 2
    # (the last is actually < 1). The coefficient of eta*dt stays nonzero.
    epsilon_cap = sp.Rational(1, 2**140)
    assert ETA*parameter_radius < epsilon_cap
    base_speed = sp.Rational(1, 2**40)
    speed_error = epsilon_cap*2**81 + epsilon_cap**2*2**(DEGREE+1)
    angular_bound = (2**81 + epsilon_cap*2**(DEGREE+1)) / (base_speed-speed_error)
    assert speed_error < base_speed/2 and angular_bound < 2**130
    assert 8*parameter_radius*2**130 < transverse_radius/2  # 2*pi < 8
    # The analytic normalized displacement is bounded by 2**130.
    value_error = 2**130*scaled_parameter/(parameter_radius-scaled_parameter)
    derivative_radius = transverse_radius/4
    assert WIDTH + derivative_radius < transverse_radius/2
    slope_error = value_error/derivative_radius
    assert value_error < sp.Rational(1, 2**239)
    assert slope_error < sp.Rational(1, 2**205)
    assert value_error < sp.Rational(1, 2**86)
    assert slope_error < sp.Rational(1, 100000)
    assert 8*scaled_parameter*(sp.Rational(1, 40000)+slope_error) < 1
    print("Actual first return, D=24 and epsilon=2^-750: opposite endpoint signs, "
          "one fixed point in the bracket, and 0 < multiplier < 1 certified.")


def check_scope():
    # H=X, S=Y**2-1: on one branch the level equation vanishes identically.
    yy = sp.Symbol("Yprime")
    vdet = -2*Y
    numerator = vdet * (1+Y)*(X-1)**2/2
    paired = numerator*vdet.subs(Y, yy) + vdet*numerator.subs(Y, yy)
    assert paired.subs({Y: -1, yy: -1}) == 0
    assert sp.expand(paired.subs({Y: 1, yy: 1}) - 8*(X-1)**2) == 0
    # At h=1 the normalized regularized mean in the explicit circle example.
    # With tan(theta/2)=s, mean[1/(a-cos theta)]=1/sqrt((a-1)(a+1)).
    a = sp.Rational(3, 2)
    mean_cos_over_den = a/sp.sqrt((a-1)*(a+1)) - 1
    assert sp.simplify(-mean_cos_over_den/4 + (3/sp.sqrt(5)-1)/4) == 0
    assert mean_cos_over_den > 0
    shifted_pole = (3-sp.sqrt(5))/2
    assert 0 < shifted_pole < 1 and sp.simplify(shifted_pole**2 - 3*shifted_pole + 1) == 0

    # In the unshifted cubic example a simple canceled root leaves zero.
    cubic = (z-sp.S.Half)*(z-3*sp.S.Half)*(z+2)
    unshifted = lift_mode(3) - sp.Rational(13, 4)*lift_mode(1) + 3*sp.S.Half
    cleared = sp.cancel(clear_on_fiber(unshifted, 3)/z**2)
    assert sp.expand(cleared - z*cubic - (h-1)*(2*z**2+h)) == 0
    assert sp.diff(cleared, z).subs({z: 0, h: 1}) == 3*sp.S.Half

    # The exact degree-24 interval is local to the middle of the n=2 branch.
    assert sp.Rational(7, 4) < R < 2 - sp.Rational(1, 16)
    # The full upper arc in Figure 2 obeys |a-2i|^2 <= 4-4y+(65/64)y^2.
    y_left = sp.Rational(1, 16)
    quadratic = sp.Rational(65, 64)
    assert -4 + 2*quadratic < 0
    assert 4 - 4*y_left + quadratic*y_left**2 < sp.Rational(63, 32)**2
    # These strict inequalities put the first positive general bound at b=21.
    assert 20**2 < 128*sp.pi < 21**2 < 192*sp.pi
    assert (21**2//2 - 1)*(2 - 1) == 219
    for degree in range(28, 20001):
        shear = degree//14
        n = shear**2//2
        band = power = shear**2
        assert 2*n+power-1 <= 2*band
        physical = 3*shear + band//shear + 2*shear
        assert 2*physical+2*shear-1 < degree
        assert physical+shear-1 <= degree and 2*shear <= degree+1
    print("Common component, double zero, unshifted cubic, regularized circle, "
          "local radius, first positive bound and budgets D=28..20000 verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O so certificate assertions are active.")
    (denominator, numerator), base_denominator = build_example()
    prove_one_enclosed(denominator, base_denominator)
    prove_crossing(denominator, numerator)
    prove_finite_return(denominator, numerator, base_denominator)
    check_scope()
