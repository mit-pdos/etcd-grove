// Package scw is generic support for stating self-checking workloads (notes/scw.md): the
// test-like programs, one per verified system, whose every machine checks its own run (until
// 2026-12-01 called drivers). It holds what the workloads' deployment checks share: AddrOk, the
// validity of a machine's address, and Decimal, the value of a decimal numeral (a port).
package scw

// AddrOk is the net extension's addrOk (Lean: Net.addrOk): a canonical a.b.c.d:p, the first octet
// 1-223, the port 1-65535 outside Linux's ephemeral range. etcd/dist's deployment.AddrOk's code
// (itself kvnet.AddrOk's), with its Decimal helper; until 2026-12-01 copied into each workload.
func AddrOk(a string) bool {
	var parts [5]string
	n := 0
	start := 0
	for i := 0; i <= len(a); i++ {
		end := i == len(a)
		if end || a[i] == '.' || a[i] == ':' {
			// three dots, then one colon, in that order
			if n >= 5 || (!end && a[i] == '.' && n >= 3) || (!end && a[i] == ':' && n != 3) || (end && n != 4) {
				return false
			}
			parts[n] = a[start:i]
			n++
			start = i + 1
		}
	}
	var v [5]uint64
	for i := 0; i < 5; i++ {
		x, ok := Decimal(parts[i], 65535)
		if !ok {
			return false
		}
		v[i] = x
	}
	return 1 <= v[0] && v[0] < 224 && v[1] <= 255 && v[2] <= 255 && v[3] <= 255 &&
		1 <= v[4] && (v[4] < 32768 || 60999 < v[4])
}

// Decimal is the value of s as a canonical decimal numeral (digits, at least one, no leading
// zero, at most five), at most max; false otherwise. AddrOk reads an address's octets and port
// with it, and the workloads read a valid address's port with it (until 2026-12-01 each kept its
// own copy).
func Decimal(s string, max uint64) (uint64, bool) {
	if len(s) == 0 || len(s) > 5 || (len(s) > 1 && s[0] == '0') {
		return 0, false
	}
	n := uint64(0)
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return 0, false
		}
		n = n*10 + uint64(s[i]-'0')
	}
	return n, n <= max
}
