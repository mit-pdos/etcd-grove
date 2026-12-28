// Package toyfield is the self-test of -field.
package toyfield

import "fmt"

type S struct {
	N int
	H fmt.Stringer
}

type T struct{ s S }

type str string

func (s str) String() string { return string(s) }

func use(s *S) { fmt.Println(s.H == nil) }

func mk(h fmt.Stringer) *S { return &S{H: h} }

func give(ok bool) fmt.Stringer {
	if ok {
		return nil
	}
	return str("x")
}

func giveOK() fmt.Stringer { return str("x") }

var global S

func BadUnset()        { use(&S{N: 1}) }
func BadNew()          { use(new(S)) }
func BadNil()          { use(&S{H: nil}) }
func BadParam()        { use(mk(nil)) }
func BadResult()       { use(&S{H: give(true)}) }
func BadLate()         { s := &S{}; use(s); s.H = str("x") }
func BadReset()        { s := mk(str("x")); s.H = nil; use(s) }
func BadGlobal()       { use(&global) }
func BadHeld()         { t := new(T); use(&t.s) }
func BadGoroutine()    { go func() { use(&S{}) }() }
func OKLiteral()       { use(&S{H: str("x")}) }
func OKParam()         { use(mk(str("x"))) }
func OKResult()        { use(&S{H: giveOK()}) }
func OKSetAfter(n int) { s := &S{N: n}; s.H = str("x"); use(s) }
