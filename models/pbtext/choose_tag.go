//go:build pbtextchoose

package pbtext

// ChooseForTest is what Choose returns in the tests' build (tag pbtextchoose).
var ChooseForTest bool

// Choose: the tests run the model at both choices.
func Choose() bool {
	return ChooseForTest
}
