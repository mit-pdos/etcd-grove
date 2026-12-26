package main

import (
	"fmt"
	"os"
	"sync"
	"time"

	"go.etcd.io/etcd/pkg/v3/netutil"
)

func main() {
	t := time.Now()
	h, err := netutil.GetDefaultHost()
	fmt.Printf("host=%q err=%v (%T) in %v\n", h, err, err, time.Since(t))
	var wg sync.WaitGroup
	var mu sync.Mutex
	res := map[string]int{}
	n, m := 64, 200
	if len(os.Args) > 1 {
		n, m = 2, 20
	}
	for i := 0; i < n; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := 0; j < m; j++ {
				h, err := netutil.GetDefaultHost()
				mu.Lock()
				res[fmt.Sprintf("%q %v", h, err)]++
				mu.Unlock()
			}
		}()
	}
	wg.Wait()
	fmt.Println(res, time.Since(t))
}
