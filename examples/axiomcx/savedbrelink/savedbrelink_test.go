package savedbrelink

import "testing"

// TestSecondSaveAfterTake: Go takes the panic.
func TestSecondSaveAfterTake(t *testing.T) {
	defer func() {
		if r := recover(); r == nil {
			t.Fatal("no panic: the second save did not put a file at the path")
		} else {
			t.Log("panicked:", r)
		}
	}()
	Run(t.TempDir(), make([]byte, 8192))
}
