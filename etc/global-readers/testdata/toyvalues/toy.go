// Package toyvalues is global-readers' self-test of -values: a Read function may load V, a Clean one does not, and VTA alone, or the
// rule by caller, cannot tell for those named CleanNew.
package toyvalues

import (
	"sync"
	"time"
)

var V int

func dirty() { println(V) }
func clean() {}

// ---- sync.Once: what this Do is given

type once struct {
	o sync.Once
	f func()
	g func()
}

func (x *once) do()              { x.o.Do(x.f) }
func newOnce(f, g func()) *once  { return &once{f: f, g: g} }
func ReadOnce()                  { var o sync.Once; o.Do(dirty) }
func ReadOnceField(x *once)      { x.do() }
func ReadOnceCaptured(f func())  { var o sync.Once; g := dirty; func() { o.Do(g) }() }
func CleanNewOnceField(x *once2) { x.o.Do(x.f) }

type once2 struct {
	o sync.Once
	f func()
}

// nothing here is reached by a Read function that needs it: the values are stored by code that no root calls
func setup() {
	newOnce(dirty, clean).do()
	(&once2{f: clean}).o.Do(clean)
	hook = dirty
	calm = clean
	table = append(table, dirty)
	byName["a"] = dirty
	keep(dirty)
	new(conv1).f = clean
	p := &escaped{}
	leak(&p.f)
	registerCleanup(clean)
	lazyField = &lazy{f: sync.OnceFunc(dirty)}
	calmField = &lazy2{f: sync.OnceFunc(clean)}
	loadedFrom(iface(dirty))
	(*sync.Once).Do(new(sync.Once), dirty)
}

// ---- package variables

var hook, calm func()

func ReadGlobal()     { hook() }
func CleanNewGlobal() { var o sync.Once; o.Do(calm) }
func ReadGlobalByDo() { var o sync.Once; o.Do(hook) }
func ReadGlobalByPhi(b bool) {
	f := calm
	if b {
		f = hook
	}
	var o sync.Once
	o.Do(f)
}

// ---- elements

var table []func()
var byName = map[string]func(){}

func ReadElement() { var o sync.Once; o.Do(table[0]) }
func ReadMap()     { var o sync.Once; o.Do(byName["a"]) }
func ReadRange() {
	for _, f := range byName {
		var o sync.Once
		o.Do(f)
	}
}

// ---- a frame that the root did not start: f is what setup passed to keep

var kept struct{ run func() }

func keep(f func()) { kept.run = func() { var o sync.Once; o.Do(f) } }

func ReadKept() { keep(clean); kept.run() }

// ---- a field written under another type of the same fields, and one whose address goes elsewhere

type conv1 struct{ f func() }
type conv2 struct {
	f func() `tag:"x"`
}

func ReadConverted(c *conv1) { c.f() }
func convert()               { (*conv2)(&conv1{}).f = dirty }

type escaped struct {
	f func()
	s string
}

func leak(p *func())         { *p = dirty }
func ReadEscaped(e *escaped) { e.f() }

// ---- sync.OnceFunc

type lazy struct {
	f func()
	n int
}
type lazy2 struct {
	n int
	f func()
}

var lazyField *lazy
var calmField *lazy2
var first = sync.OnceFunc(clean)
var second = sync.OnceFunc(dirty)
var value = sync.OnceValue(func() int { return V })
var zero = sync.OnceValue(func() int { return 0 })

func CleanNewOnceFunc()      { first() }
func ReadOnceFunc()          { second() }
func ReadOnceValue()         { println(value()) }
func CleanNewOnceValue()     { println(zero()) }
func ReadOnceFuncField()     { lazyField.f() }
func CleanNewOnceFuncField() { calmField.f() }
func ReadOnceFuncHere()      { sync.OnceFunc(dirty)() }
func ReadOnceFuncHanded()    { time.AfterFunc(1, second) }
func ReadOnceFuncUnknown()   { box.(func())() }
func ReadOnceFuncChan()      { (<-ch)() }

var box any = sync.OnceFunc(dirty)
var ch = make(chan func(), 1)

func init() { ch <- sync.OnceFunc(dirty) }

// ---- handed to the runtime

func ReadHandedField(x *once)  { time.AfterFunc(1, x.f) }
func CleanNewHanded(x *once2)  { time.AfterFunc(1, x.f) }
func registerCleanup(f func()) { time.AfterFunc(1, f) }
func iface(f func()) any       { return f }
func loadedFrom(x any)         { box = x }
func ReadHandedUnknown()       { time.AfterFunc(1, box.(func())) }

// ---- results

type maker interface{ make() func() }
type dirtyMaker struct{}
type calmMaker struct{}

func (dirtyMaker) make() func() { return dirty }
func (calmMaker) make() func()  { return clean }
func result() func()            { return hook }
func pair() (func(), func())    { return clean, hook }
func ReadResult()               { var o sync.Once; o.Do(result()) }
func ReadPair()                 { _, f := pair(); var o sync.Once; o.Do(f) }
func ReadInvoked()              { var m maker = dirtyMaker{}; var o sync.Once; o.Do(m.make()) }
func CleanNewInvoked()          { var o sync.Once; o.Do(calmMaker{}.make()) }
func ReadUnmade(m maker)        { var o sync.Once; o.Do(m.make()) }

// ---- a function whose value is called

func apply(f func()) { f() }

var by = apply

func ReadByValue()     { by(hook) }
func CleanNewByValue() { by(calm) }
func ReadMethodValue() { var o sync.Once; d := o.Do; d(hook) }

// ---- a named function type

type named func()

func (f named) again() any { return f }

type againer interface{ again() any }

func ReadNamed(a againer) { a.again().(named)() }
func CleanNewNamed(a any) { a.(calmNamed)() }

type calmNamed func()

func setup2() { println(named(hook), calmNamed(calm)) }
