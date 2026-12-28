// The Go model of net/netip (Go 1.27.3): the one declaration Code/net/netip.toml's [model] table
// replaces. Everything else of the package is Go's own.

package netip

// MODEL: AddrFromSlice is Go's (netip.go:348), its two slice-to-array conversions written element
// by element: Perennial's semantics has no rule for the conversion ([4]byte(slice) is stuck). This
// model goes if Perennial gains one.
// The switch gives each a slice of exactly the array's length, so the conversion cannot panic, and
// the literal reads the same elements into the same array.
func AddrFromSlice(slice []byte) (ip Addr, ok bool) {
	switch len(slice) {
	case 4:
		return AddrFrom4([4]byte{slice[0], slice[1], slice[2], slice[3]}), true
	case 16:
		return AddrFrom16([16]byte{slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
			slice[8], slice[9], slice[10], slice[11], slice[12], slice[13], slice[14], slice[15]}), true
	}
	return Addr{}, false
}
