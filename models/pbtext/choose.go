//go:build !pbtextchoose

package pbtext

// Choose is an arbitrary boolean: the model's choice point for internal/detrand.Bool (MODEL: its
// GooseLang model is to be Perennial's internal/gomodel.Choose, trusted as pbcodec's Stuck is). In
// Go it is false.
func Choose() bool {
	return false
}
