package savedbwriteto

import "testing"

func mustPanic(t *testing.T, f func()) {
	defer func() {
		r := recover()
		if r == nil {
			t.Fatal("no panic")
		}
		t.Logf("panic: %v", r)
	}()
	f()
}

func TestPanic(t *testing.T) { mustPanic(t, func() { RunPanic(t.TempDir()) }) }
func TestEmpty(t *testing.T) { mustPanic(t, func() { RunEmpty(t.TempDir(), []byte("not empty")) }) }
func TestNeg(t *testing.T)   { mustPanic(t, func() { RunNeg(t.TempDir()) }) }
