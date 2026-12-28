// Package toyoptions: with -options C.Opts=With and -callers dial=New; a Bad function breaks one of them.
package toyoptions

type Opt func(*int)

type C struct {
	N    int
	Opts []Opt
}

func With() Opt  { return func(n *int) { *n = 0 } }
func Never()     {}
func Other() Opt { return func(n *int) { *n = 1 } }

func New(c C) int { return dial(c.Opts) }

func dial(o []Opt) int {
	n := 2
	for _, f := range o {
		f(&n)
	}
	return n
}

func through(c C) int { d := c; return New(d) }

func OKLiteral() int { return New(C{N: 1, Opts: []Opt{With()}}) }
func OKSecond() int  { return New(C{Opts: []Opt{Other(), With()}}) }
func OKCopied() int  { return through(C{Opts: []Opt{With()}}) }
func OKPointer() int { c := &C{Opts: []Opt{With()}}; return New(*c) }

func BadMissing() int { return New(C{N: 1}) }
func BadZero() int    { return New(C{}) }
func BadOther() int   { return New(C{Opts: []Opt{Other()}}) }
func BadLater() int   { c := C{Opts: []Opt{With()}}; c.Opts = nil; return New(c) }
func BadAddress() int { c := C{Opts: []Opt{With()}}; p := &c.Opts; *p = nil; return New(c) }
func BadBranch(b bool) int {
	c := C{N: 1}
	if b {
		c.Opts = []Opt{With()}
	}
	return New(c)
}
func BadElement() int { o := []Opt{With()}; o[0] = Other(); return New(C{Opts: o}) }
func BadCaller() int  { return dial(nil) }
func BadValue() int   { f := dial; return f([]Opt{With()}) }
