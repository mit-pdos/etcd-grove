// Package toyinit: the closure that writes S.F is made at package initialization, by a function BadInit does not reach.
package toyinit

type S struct{ F string }

type opt func(*S)

func Set(*S)            {}
func With(f string) opt { return func(s *S) { s.F = f } }

var atInit = With("z")

func BadInit() { atInit(&S{}) }
func OKNone()  {}
