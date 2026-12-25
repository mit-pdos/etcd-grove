// Package toyhanded: with -whole, functions that are only stored, and then given to code that is not followed. Without -whole all
// are reported.
package toyhanded

import (
	"reflect"
	"runtime"
	"time"

	"github.com/mit-pdos/etcd-grove/etc/global-readers/testdata/toywhole/table"
)

type T struct{ n int }

func final(*T)      { table.Get(0) }
func timer()        { table.Get(1) }
func called(uint8)  { table.Get(2) }
func hidden(uint16) { table.Get(3) }
func stored(uint32) { table.Get(4) }

type box struct {
	fin func(*T)
	tim func()
}
type Open struct{ F func(uint8) }
type closed struct{ f func(uint16) }

func BadFinalizer() { b := &box{fin: final}; runtime.SetFinalizer(&T{}, b.fin) }
func BadFinalizerAny() {
	b := &box{fin: final}
	var f any = b.fin
	setFinalizer(f)
}
func setFinalizer(f any) { runtime.SetFinalizer(&T{}, f) }
func BadTimer()          { b := &box{tim: timer}; time.AfterFunc(1, b.tim) }
func BadReflect() {
	o := &Open{called}
	reflect.ValueOf(o).Elem().Field(0).Call([]reflect.Value{reflect.ValueOf(uint8(1))})
}

// reflect panics: the field is not exported.
func OKNewReflect() {
	o := &closed{hidden}
	reflect.ValueOf(o).Elem().Field(0).Call(nil)
}

var sink struct{ f func(uint32) }

func OKNewStored() { sink.f = stored }
