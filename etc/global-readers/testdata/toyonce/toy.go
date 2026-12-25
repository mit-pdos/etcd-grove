// Package toyonce is toywhole's continuation: what is given to one sync.Once is not run by another.
package toyonce

import (
	"sync"

	"github.com/mit-pdos/etcd-grove/etc/global-readers/testdata/toywhole/table"
)

func dirty() { table.Get(0) }
func clean() {}

var once = sync.OnceFunc(func() { table.Get(0) })
var cleanOnce = sync.OnceFunc(func() {})

func BadOnce()   { once() }
func OKNewOnce() { cleanOnce() }

// What these give to Do comes from memory, so main.go's rule on parameters does not tell the two apart.
var o1, o2 sync.Once

type job struct{ f func() }

func BadDo()   { o1.Do((&job{dirty}).f) }
func OKNewDo() { o2.Do((&job{clean}).f) }
