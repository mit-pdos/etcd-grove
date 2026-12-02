package scw

import "testing"

func TestAddrOk(t *testing.T) {
	for a, want := range map[string]bool{
		"10.0.0.1:1024":         true,
		"223.255.255.255:65535": true,
		"10.0.0.1:61000":        true,
		"10.0.0.1:32768":        false, // ephemeral
		"10.0.0.1:60999":        false,
		"0.1.2.3:80":            false,
		"224.0.0.1:80":          false,
		"10.0.0.01:80":          false, // leading zero
		"10.0.0.1:0":            false,
		"10.0.0:80":             false,
		"10.0.0.1.2:80":         false,
		"10.0.0.1":              false,
		"10.0.0.256:80":         false,
		"10.0.0.1:123456":       false,
		"":                      false,
	} {
		if got := AddrOk(a); got != want {
			t.Errorf("AddrOk(%q) = %v, want %v", a, got, want)
		}
	}
}
