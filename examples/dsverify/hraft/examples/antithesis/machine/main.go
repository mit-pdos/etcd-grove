//go:build antithesismachine && covmachine

// Command machine is one machine of the traced deployment (package antithesis), for the runs of
// examples/dsverify/hraftantithesis (tags antithesismachine and covmachine, the latter for disk.Describe: not in the kit's build):
//
//	machine server<i> DIR    server i (1..N) over its data directory DIR
//	machine client<c>        client c (0..M-1): hraftnet.Client, unchanged
//	machine collector FILE   the collector, its stream written to FILE
//	machine orch             the orchestrator
//
// The deployment is antithesis.NewDeployment(ANT_SERVERS, ANT_CLIENTS, ANT_PREVOTE=1); the
// timers ANT_HB_MS (heartbeat and election timeouts, lease; default 300) and ANT_COMMIT_MS
// (default 50); the orchestrator's ANT_OPS (operations per client, default 20), ANT_WARM_MS
// (admin alone first, default 500) and ANT_ADMIN_MS (most time between admin requests, default
// 1000).
package main

import (
	"fmt"
	"os"
	"strconv"
	"strings"
	"time"

	"github.com/hashicorp/raft/examples/antithesis"
	"github.com/hashicorp/raft/examples/antithesis/collector"
	"github.com/hashicorp/raft/examples/hraftnet"
	"github.com/hashicorp/raft/examples/hraftnet/disk"
)

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil && v >= 0 {
		return v
	}
	return def
}

func main() {
	if len(os.Args) < 2 {
		panic("usage: machine server<i> DIR | client<c> | collector FILE | orch")
	}
	dep := antithesis.NewDeployment(envInt("ANT_SERVERS", 3), envInt("ANT_CLIENTS", 3), os.Getenv("ANT_PREVOTE") == "1")
	tm := antithesis.Timing{Heartbeat: time.Duration(envInt("ANT_HB_MS", 300)) * time.Millisecond,
		Commit: time.Duration(envInt("ANT_COMMIT_MS", 50)) * time.Millisecond}
	w := os.Args[1]
	switch {
	case w == "orch":
		antithesis.Orch(dep, uint64(envInt("ANT_OPS", 20)), uint64(envInt("ANT_WARM_MS", 500)),
			uint64(envInt("ANT_ADMIN_MS", 1000)))
		fmt.Println("orch: done")
	case w == "collector" && len(os.Args) == 3:
		s, err := collector.New(os.Args[2], collector.All{collector.NewSteps(), collector.NewChecker(dep.ServerNames(), dep.PreVote)})
		if err != nil {
			panic(err)
		}
		go func() {
			for {
				time.Sleep(5 * time.Second)
				fmt.Println("collector: " + collector.Stats(s))
			}
		}()
		if err := collector.Serve(dep.Collector, s); err != nil {
			panic(err)
		}
	case strings.HasPrefix(w, "client"):
		c, err := strconv.ParseUint(w[6:], 10, 64)
		if err != nil {
			panic(err)
		}
		hraftnet.Client(dep.Kit, c)
	case strings.HasPrefix(w, "server") && len(os.Args) == 3:
		i, err := strconv.ParseUint(w[6:], 10, 64)
		if err != nil || i == 0 {
			panic("machine: bad server " + w)
		}
		fmt.Println("machine: " + w + " starts on " + os.Args[2] + ": " + disk.Describe(os.Args[2]))
		antithesis.Server(dep, i-1, os.Args[2], tm)
		panic("machine: server returned")
	default:
		panic("machine: no machine " + strings.Join(os.Args[1:], " "))
	}
}
