// Package toy is global-readers' self-test: Read* must be reported, Clean* must not.
package toy

import (
	"flag"
	"time"
)

var V = 5 * time.Second

func load() time.Duration { return V }

func ReadDirect() time.Duration { return V }
func ReadGo()                   { go load() }
func ReadDefer()                { defer load() }
func ReadTimer()                { time.AfterFunc(1, func() { load() }) }

type I interface{ M() }
type A struct{}
type B struct{}

func (A) M() { load() }
func (B) M() {}

func callI(i I) { i.M() }
func ReadInterface(b bool) {
	var i I = B{}
	if b {
		i = A{}
	}
	callI(i)
}

type S struct{ f func() }

var held = &S{f: func() { load() }}

func (s *S) run() { s.f() }
func ReadField()  { held.run() }

func attach(f func()) { g := func() { f() }; go g() }
func via(f func())    { attach(f) }

func ReadCallback()      { via(func() { load() }) }
func ReadFieldCallback() { via(held.f) } // not a closure of a reached function: the fallback
func ReadMethodValue()   { via(A{}.M) }
func ReadReassigned(b bool) {
	f := func() {}
	if b {
		f = held.f
	}
	via(f)
}

var fs = flag.NewFlagSet("toy", flag.ContinueOnError)

func Bind()                                { fs.DurationVar(&V, "v", V, "") }
func ReadAlias() string                    { return fs.Lookup("v").Value.String() }
func deref(p *time.Duration) time.Duration { return *p }

// ReadParam passes the address on and reads through the parameter.
func ReadParam() time.Duration { return deref(&V) }

func CleanCallback()            { via(func() {}) } // shares attach with ReadCallback
func CleanStore()               { V = 6 * time.Second }
func CleanLocal() time.Duration { d := time.Second; return d }

type box struct{ d time.Duration }

// CleanOther loads a duration through a pointer that is another variable's.
func CleanOther(b *box) time.Duration { return b.d }

type wrapped time.Duration

func (w *wrapped) N() { _ = (*time.Duration)(w).String() }

type J interface{ N() }

func hide(p *time.Duration) J { return (*wrapped)(p) }

var hiddenV = hide(&V)

// ReadBack reads through the pointer converted there and back.
func ReadBack() { hiddenV.N() }

// CleanString calls the same String on another duration's address.
func CleanString(b *box) string     { return other(&b.d) }
func other(p *time.Duration) string { return p.String() }
