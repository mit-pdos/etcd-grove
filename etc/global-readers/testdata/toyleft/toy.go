// Package toyleft: an initializer leaves a goroutine that calls what it is sent and reads a table, so every root is reported.
package toyleft

import "github.com/mit-pdos/etcd-grove/etc/global-readers/testdata/toywhole/table"

var c = make(chan int)

func init() {
	go func() {
		for i := range c {
			table.Get(i)
		}
	}()
}

func BadSend()    { c <- 1 }
func BadNothing() {}

func NotEntry(f func()) { f() }
