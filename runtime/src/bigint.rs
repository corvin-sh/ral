//! Fixed-capacity signed magnitude integer for a source-declared bit bound.
//! No heap allocation, GC or reference counts in a language value. The verifier
//! proves that each evaluated operation remains in its nominal bit domain.
use std::cmp::Ordering;
use std::ops::{Add, Mul, Neg, Sub};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BigInt<const LIMBS: usize> {
    negative: bool,
    limbs: [u64; LIMBS],
}

impl<const LIMBS: usize> BigInt<LIMBS> {
    pub const fn from_verified_limbs(negative: bool, limbs: [u64; LIMBS]) -> Self {
        Self { negative, limbs }
    }
    pub fn parse_decimal(text: &str, bits: usize) -> Result<Self, &'static str> {
        if bits == 0 || bits > LIMBS.saturating_mul(64) || LIMBS != bits.div_ceil(64) {
            return Err("invalid declared bigint capacity");
        }
        let (negative, digits) = text.strip_prefix('-').map_or((false, text), |digits| (true, digits));
        if digits.is_empty()
            || digits.len() > bits.saturating_mul(4).saturating_add(1)
            || digits.len() > 1 && digits.starts_with('0')
            || negative && digits == "0"
            || !digits.bytes().all(|b| b.is_ascii_digit())
        {
            return Err("noncanonical bigint");
        }
        let mut limbs = [0u64; LIMBS];
        for digit in digits.bytes() {
            let mut carry = u128::from(digit - b'0');
            for limb in &mut limbs {
                let next = u128::from(*limb) * 10 + carry;
                *limb = next as u64;
                carry = next >> 64;
            }
            if carry != 0 {
                return Err("bigint exceeds declared bits");
            }
        }
        if bits % 64 != 0 && limbs[LIMBS - 1] >> (bits % 64) != 0 {
            return Err("bigint exceeds declared bits");
        }
        Ok(Self { negative, limbs })
    }

    fn is_zero(&self) -> bool {
        self.limbs.iter().all(|limb| *limb == 0)
    }

    fn magnitude_cmp(&self, other: &Self) -> Ordering {
        for i in (0..LIMBS).rev() {
            match self.limbs[i].cmp(&other.limbs[i]) {
                Ordering::Equal => (),
                order => return order,
            }
        }
        Ordering::Equal
    }

    fn magnitude_add(&self, other: &Self) -> Self {
        let mut limbs = [0; LIMBS];
        let mut carry = 0u128;
        for (i, limb) in limbs.iter_mut().enumerate() {
            let sum = self.limbs[i] as u128 + other.limbs[i] as u128 + carry;
            *limb = sum as u64;
            carry = sum >> 64;
        }
        assert_eq!(carry, 0, "verified bigint capacity exceeded");
        Self {
            negative: self.negative,
            limbs,
        }
    }

    // Caller provides the greater or equal magnitude as `self`.
    fn magnitude_sub(&self, other: &Self) -> Self {
        let mut limbs = [0; LIMBS];
        let mut borrow = 0u128;
        for (i, limb) in limbs.iter_mut().enumerate() {
            let left = self.limbs[i] as u128;
            let right = other.limbs[i] as u128 + borrow;
            if left >= right {
                *limb = (left - right) as u64;
                borrow = 0;
            } else {
                *limb = ((1u128 << 64) + left - right) as u64;
                borrow = 1;
            }
        }
        assert_eq!(borrow, 0, "verified bigint subtraction underflow");
        let negative = self.negative && limbs.iter().any(|limb| *limb != 0);
        Self { negative, limbs }
    }
}

impl<const LIMBS: usize> std::fmt::Display for BigInt<LIMBS> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut limbs = self.limbs;
        let mut digits = Vec::new();
        digits
            .try_reserve(LIMBS.saturating_mul(64))
            .map_err(|_| std::fmt::Error)?;
        loop {
            let mut rest = 0u128;
            for limb in limbs.iter_mut().rev() {
                let value = (rest << 64) | u128::from(*limb);
                *limb = (value / 10) as u64;
                rest = value % 10;
            }
            digits.push(b'0' + rest as u8);
            if limbs.iter().all(|limb| *limb == 0) {
                break;
            }
        }
        if self.negative {
            formatter.write_str("-")?;
        }
        for digit in digits.iter().rev() {
            formatter.write_str(std::str::from_utf8(std::slice::from_ref(digit)).map_err(|_| std::fmt::Error)?)?;
        }
        Ok(())
    }
}

impl<const LIMBS: usize> Ord for BigInt<LIMBS> {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.negative, other.negative) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (true, true) => self.magnitude_cmp(other).reverse(),
            (false, false) => self.magnitude_cmp(other),
        }
    }
}
impl<const LIMBS: usize> PartialOrd for BigInt<LIMBS> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl<const LIMBS: usize> Neg for BigInt<LIMBS> {
    type Output = Self;
    fn neg(mut self) -> Self {
        if !self.is_zero() {
            self.negative = !self.negative;
        }
        self
    }
}
impl<const LIMBS: usize> Add for BigInt<LIMBS> {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        if self.negative == other.negative {
            return self.magnitude_add(&other);
        }
        match self.magnitude_cmp(&other) {
            Ordering::Greater => self.magnitude_sub(&other),
            Ordering::Less => other.magnitude_sub(&self),
            Ordering::Equal => Self {
                negative: false,
                limbs: [0; LIMBS],
            },
        }
    }
}
impl<const LIMBS: usize> Sub for BigInt<LIMBS> {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        self + (-other)
    }
}
impl<const LIMBS: usize> Mul<i64> for BigInt<LIMBS> {
    type Output = Self;
    fn mul(self, factor: i64) -> Self {
        let unsigned = factor.unsigned_abs() as u128;
        let mut limbs = [0; LIMBS];
        let mut carry = 0u128;
        for (i, limb) in limbs.iter_mut().enumerate() {
            let product = (self.limbs[i] as u128) * unsigned + carry;
            *limb = product as u64;
            carry = product >> 64;
        }
        assert_eq!(carry, 0, "verified bigint product capacity exceeded");
        let negative = (self.negative ^ (factor < 0)) && limbs.iter().any(|limb| *limb != 0);
        Self { negative, limbs }
    }
}
impl<const LIMBS: usize> Mul<BigInt<LIMBS>> for i64 {
    type Output = BigInt<LIMBS>;
    fn mul(self, other: BigInt<LIMBS>) -> Self::Output {
        other * self
    }
}

#[cfg(test)]
mod tests {
    use super::BigInt;

    #[test]
    fn carry_borrow_sign_and_order_cross_native_word_boundary() {
        let boundary = BigInt::<3>::from_verified_limbs(false, [0, 1, 0]);
        let one = BigInt::<3>::from_verified_limbs(false, [1, 0, 0]);
        let below = BigInt::<3>::from_verified_limbs(false, [u64::MAX, 0, 0]);
        assert_eq!(below + one, boundary);
        assert_eq!(boundary - one, below);
        assert_eq!(-boundary + boundary, BigInt::<3>::from_verified_limbs(false, [0, 0, 0]));
        assert!(-boundary < -one);
        assert_eq!(boundary * -2, BigInt::<3>::from_verified_limbs(true, [0, 2, 0]));
        assert_eq!(-2 * boundary, boundary * -2);
    }

    #[test]
    fn multiplication_by_signed_minimum_is_not_abs_overflow() {
        let one = BigInt::<3>::from_verified_limbs(false, [1, 0, 0]);
        let expected = BigInt::<3>::from_verified_limbs(true, [i64::MIN.unsigned_abs(), 0, 0]);
        assert_eq!(one * i64::MIN, expected);
        assert_eq!((-one) * i64::MIN, -expected);
        assert_eq!(
            -BigInt::<3>::from_verified_limbs(false, [0, 0, 0]),
            BigInt::<3>::from_verified_limbs(false, [0, 0, 0])
        );
    }
}
