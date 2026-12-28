package snaprelheld

import "testing"

// TestReleaseOfATakenFile: Go takes the panic.
func TestReleaseOfATakenFile(t *testing.T) {
	defer func() {
		if r := recover(); r == nil {
			t.Fatal("no panic: the release kept the file")
		} else {
			t.Log("panicked:", r)
		}
	}()
	Run(t.TempDir(), make([]byte, 8192))
}
