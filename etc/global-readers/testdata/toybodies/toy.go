// Package toybodies: with -bodies, a Bad function runs one with a translated body (Body*) that reads table, or calls one that does; in an OK
// function only others read it.
package toybodies

import "github.com/mit-pdos/etcd-grove/etc/global-readers/testdata/toywhole/table"

type T struct{ n int }

func BodyReads() int          { return table.T[0] }
func (*T) BodyMethod() int    { return table.T[0] }
func BodyClosure() func() int { return func() int { return table.T[0] } }
func BodyCalls() int          { return trusted() }
func BodyWrapped() int        { var i interface{ named() int } = &T{}; return i.named() }

func trusted() int              { return named() }
func (t *T) named() int         { return named() }
func named() int                { return table.Get(1) }
func callback(f func() int) int { return f() } // not in the list

func BadDirect() int   { return BodyReads() }
func BadMethod() int   { return (&T{}).BodyMethod() }
func BadClosure() int  { return BodyClosure()() }
func BadCallback() int { return callback(BodyReads) }
func OKTrusted() int   { return BodyCalls() }
func OKWrapped() int   { return BodyWrapped() }
