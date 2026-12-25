// Package toyvars: Bad functions reach a function that mentions a variable of package table, OK functions do not.
package toyvars

import "github.com/mit-pdos/etcd-grove/etc/global-readers/testdata/toyvars/table"

type getter interface{ get() int }
type a struct{}
type b struct{}

func (a) get() int { return table.Get(0) }
func (b) get() int { return table.Double(0) }

func BadDirect() int    { return table.T[0] }
func BadAddress() *int  { return &table.T[1] }
func BadCall() int      { return table.Get(1) }
func BadSlice() int     { return table.Slice()[0] }
func BadGo()            { go func() { table.Lookup(1) }() }
func BadValue() int     { return table.Fn()(1) }
func BadInterface() int { var g getter = a{}; return g.get() }
func BadCut() int       { return cutHere() }
func cutHere() int      { return table.Get(2) }
func OKCall() int       { return table.Double(1) }
func OKNothing() int    { return 0 }
