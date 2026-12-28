// Package toynames: Bad functions call Set or write S.F, OK functions do not.
package toynames

type S struct {
	F string
	G int
}

type opt func(*S)

func Set(s *S)          { s.F = "x" }
func With(f string) opt { return func(s *S) { s.F = f } }
func num(g int) opt     { return func(s *S) { s.G = g } }
func apply(s *S, os []opt) {
	for _, o := range os {
		o(s)
	}
}

type setter interface{ set(*S) }
type a struct{}
type b struct{}

func (a) set(s *S) { s.F = "a" }
func (b) set(s *S) { s.G = 1 }

func BadCall()            { Set(&S{}) }
func BadGo()              { go func() { Set(&S{}) }() }
func BadWrite() S         { s := S{G: 1}; s.F = "y"; return s }
func BadLiteral() *S      { return &S{F: "y"} }
func BadWhole(p *S)       { *p = mk() }
func BadAddress() *string { s := &S{}; return &s.F }
func BadOption()          { apply(&S{}, []opt{num(1), With("f")}) }
func BadIface()           { var x setter = a{}; x.set(&S{}) }

func mk() S { return S{F: "z"} }

type T S

func BadConvert(p *S, t T) { *p = S(t) }

func OKRead(s *S) string { return s.F }
func OKOther(s *S)       { s.G = 3 }
func OKOption()          { apply(&S{}, []opt{num(1)}) }
func OKIface()           { var x setter = b{}; x.set(&S{}) }
func mkG() S             { return S{G: 2} }

func OKWhole(p *S)  { *p = mkG() }
func OKCopy(s *S) S { t := *s; return t }

func cutHere() { Set(&S{}) }
func BadCut()  { cutHere() }
