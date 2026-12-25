// Package toywhole: with -whole, Bad functions reach table.Get, OKNew functions do not. Without -whole, OKNew functions are
// reported too: that is the precision -whole adds.
package toywhole

import (
	"errors"
	"fmt"
	"sync"
	"sync/atomic"
	"time"

	"github.com/mit-pdos/etcd-grove/etc/global-readers/testdata/toywhole/table"
)

func dirty() { table.Get(0) }
func clean() {}

// Function values in package variables.
var hook = func() { table.Get(0) }
var named = dirty
var once = sync.OnceFunc(func() { table.Get(0) })
var value = sync.OnceValue(func() int { return table.Get(0) })
var aliased = sync.OnceFunc(func() { table.Get(1) })
var alias = aliased
var hooks = map[string]func(){"a": func() { table.Get(2) }}

func BadHook()      { hook() }
func BadNamed()     { named() }
func BadOnce()      { once() }
func BadValue() int { return value() }
func BadAlias()     { alias() }
func BadHooks()     { hooks["a"]() }
func BadAddress()   { p := &hook; (*p)() }
func BadPassed()    { run(once) }
func run(f func())  { f() }

type job struct{ f func() }

// Method values, method expressions, callbacks to the runtime.
type getter interface{ get() }
type a struct{ n int }
type b struct{ n int }

func (a) get()       { table.Get(0) }
func (b) get()       {}
func (*a) ptr()      { table.Get(1) }
func BadBound()      { js := []func(){a{}.get}; js[0]() }
func BadThunk()      { js := []func(a){a.get}; js[0](a{}) }
func BadIfaceBound() { var g getter = a{}; js := []func(){g.get}; js[0]() }
func BadTimer()      { time.AfterFunc(1, dirty) }
func BadGo()         { c := make(chan func(), 1); c <- dirty; go (<-c)() }
func BadDefer()      { j := &job{dirty}; defer j.f() }

// Interfaces: the types that a reached function, or an initializer, puts in one.
var kept getter = a{}

type wrap struct{ getter }
type embeds struct{ a }

func call(gs map[int]getter)    { gs[0].get() }
func unreached() map[int]getter { return map[int]getter{0: a{}} }
func mk(n int) map[int]getter   { return map[int]getter{0: b{n}} }
func BadKept()                  { kept.get() }
func BadWrap()                  { call(map[int]getter{0: wrap{a{}}}) }
func BadEmbeds()                { call(map[int]getter{0: embeds{}}) }

type str struct{ n int }

func (str) String() string { table.Get(0); return "" }
func BadPrint()            { fmt.Println(str{1}) }

type myErr struct{ n int }

func (*myErr) Error() string { return "" }
func (e *myErr) read()       { table.Get(e.n) }
func OKNewAssert() {
	var err error = errors.New("x")
	if e, ok := err.(*myErr); ok {
		e.read()
	}
	switch e := err.(type) {
	case *myErr:
		e.read()
	}
}

type madeErr struct{ n int }

func (*madeErr) Error() string { return "" }
func (e *madeErr) read()       { table.Get(e.n) }
func fail(n int) error         { return &madeErr{n} }
func BadAssert() {
	if e, ok := fail(1).(*madeErr); ok {
		e.read()
	}
}
func BadAssertPlain() { fail(1).(*madeErr).read() }
func BadSwitch() {
	switch e := fail(1).(type) {
	case *madeErr:
		e.read()
	}
}
func BadElse() {
	if _, ok := errors.New("x").(*myErr); !ok {
		dirty()
	}
}

// A field of a value in an interface can be taken out by reflection.
type holder struct{ E inner }
type inner struct{ n int }

func (inner) read() { table.Get(0) }
func BadField() {
	var x any = holder{}
	fmt.Println(x)
	var y any = x
	if i, ok := y.(inner); ok {
		i.read()
	}
}

// What a closure captured in a run that the root did not start.
func option(f func()) func() { return func() { f() } }

var options = []func(){option(dirty)}

func BadCaptured() { option(clean)(); options[0]() }

// Facts: -check C.Nil==, C.Name==, C.On==, C.Set==, C.Addr==; -assume C.Scheme!=https, isOK true to OKNewAssume.
type C struct {
	Nil, Set, Addr *int
	Name, Scheme   string
	On             bool
}
type D C

func (c *C) empty() bool { return c.Name == "" && !c.On }
func OKNewNil() {
	c := C{Scheme: "x"}
	if c.Name != "" || !c.empty() {
		dirty()
	}
	d := &C{Scheme: c.Scheme}
	if d.Nil != nil {
		dirty()
	}
}

// P is given to the root: nobody stores to it, and its fields may still be anything.
type P struct{ Name string }

func BadParam(ps []P) {
	if ps[0].Name != "" {
		dirty()
	}
}
func OKNewScheme(s string) {
	d := &C{Scheme: s}
	if d.Scheme == "https" {
		dirty()
	}
}
func BadScheme(s string) {
	d := &C{Scheme: s}
	if d.Scheme == "http" {
		dirty()
	}
}
func BadSet(n int) {
	d := &C{}
	set(d, &n)
	if d.Set != nil {
		dirty()
	}
}
func set(d *C, p *int) { d.Set = p }
func BadAddr(n int) {
	d := &C{}
	p := &d.Addr
	*p = &n
	if d.Addr != nil {
		dirty()
	}
}
func BadConvert(n int) {
	x := D{Set: &n}
	d := C(x)
	if d.Set != nil {
		dirty()
	}
}
func BadConvertPtr(n int) {
	x := &C{}
	(*D)(x).Set = &n
	d := (*C)(&D{Set: &n})
	if d.Set != nil {
		dirty()
	}
}
func BadZero() {
	d := &C{}
	if d.Nil == nil {
		dirty()
	}
}
func isOK(s string) bool { return s == "ok" }
func OKNewAssume(s string) {
	if isOK(s) {
		return
	}
	dirty()
}
func BadAssume(s string) {
	if isOK(s) {
		return
	}
	dirty()
}

// An edge that TestWhole cuts: only from cutHere.
func OKNewCut()  { cutHere() }
func cutHere()   { dirty() }
func BadNotCut() { cutHere(); dirty() }

// A parameter that only constants are passed to, by callers that run.
func dial(scheme string) {
	if scheme == "https" {
		dirty()
	}
}
func OKNewConst()         { dial("tcp"); dial("http") }
func BadConst()           { dial("tcp"); dial("https") }
func BadParamOf(s string) { dial(s) }
func BadConstValue() {
	d := []func(string){dial}
	d[0](fmt.Sprint("https"))
}

// Out of sight of the call graph: unsafe memory.
var av atomic.Value
var ap atomic.Pointer[job]

func BadAtomic()        { av.Store(dirty); av.Load().(func())() }
func BadAtomicPointer() { ap.Store(&job{dirty}); ap.Load().f() }
