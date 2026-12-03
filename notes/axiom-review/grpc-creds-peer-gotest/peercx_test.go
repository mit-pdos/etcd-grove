package peercx

import "testing"

func run(t *testing.T, f func()) {
	defer func() {
		r := recover()
		t.Logf("recovered: %v", r)
		if r == nil {
			t.Fatal("no panic")
		}
	}()
	f()
}

func TestA(t *testing.T) { run(t, MainA) }
func TestB(t *testing.T) { run(t, MainB) }
