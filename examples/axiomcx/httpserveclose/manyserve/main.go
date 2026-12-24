// Command manyserve: more than 2^20 - 1 http.Serve calls on one listener at once panic (internal/poll/fd_mutex.go:156-159).
// It takes several GB of memory; no test runs it.
package main

import (
	"fmt"
	"net"
	"net/http"
	"time"
)

func main() {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		panic(err)
	}
	for i := 0; i < 1<<20+16; i++ {
		go http.Serve(l, http.NotFoundHandler())
	}
	time.Sleep(20 * time.Second)
	fmt.Println("no panic")
}
