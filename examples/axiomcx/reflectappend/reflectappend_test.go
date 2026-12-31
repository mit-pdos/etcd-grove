// Package reflectappend: was the old axiom of reflect.Append (notes/axiom-review/reflect-append.md)
// false of Go? It had no premise on the slice's length, and Append panics when len+1 overflows an int.
package reflectappend

import (
	"math"
	"reflect"
	"testing"
)

// obj has the fields of examples/k8s/etcd3's Obj, the only element type of the spec.
type obj struct {
	Namespace, Name, UID, Value, Node, App string
	ResourceVersion                        uint64
	Annotated                              bool
}

func panics(f func()) (r any) {
	defer func() { r = recover() }()
	f()
	return nil
}

// The panic exists: elements of size zero let a slice be as long as an int allows.
func TestOverflowZeroSize(t *testing.T) {
	s := make([]struct{}, math.MaxInt)
	r := panics(func() { reflect.Append(reflect.ValueOf(&s).Elem(), reflect.ValueOf(struct{}{})) })
	if r != "reflect.Value.Grow: slice overflow" {
		t.Fatalf("got %v", r)
	}
}

// No []obj is that long, nor within a factor 2^15 of it: the runtime refuses to make one.
func TestNoSuchObjSlice(t *testing.T) {
	for _, n := range []int{math.MaxInt, 1 << 47} {
		if r := panics(func() { _ = make([]obj, n) }); r == nil {
			t.Fatalf("make([]obj, %d) returned", n)
		}
	}
}

// What the spec says of the result: with spare capacity it shares the backing array, without it does not;
// the variable is unchanged.
func TestResult(t *testing.T) {
	for _, spare := range []int{0, 1} {
		s := make([]obj, 2, 2+spare)
		s[1].Name = "b"
		o := obj{Name: "c"}
		v := reflect.ValueOf(&s).Elem()
		w := reflect.Append(v, reflect.ValueOf(&o).Elem()).Interface().([]obj)
		if len(s) != 2 || len(w) != 3 || w[1].Name != "b" || w[2] != o || cap(w) < 3 {
			t.Fatalf("spare %d: s %v w %v", spare, s, w)
		}
		if shares := &w[0] == &s[0]; shares != (spare == 1) {
			t.Fatalf("spare %d: shares %v", spare, shares)
		}
	}
}
