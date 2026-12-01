package quepaxanet

import (
	"bytes"
	"fmt"
	"io"
	"os"
	"os/exec"
	"testing"
	"time"
)

// epochServerVar: a process with it set is one QuePaxa replica of TestEpochSummaryFewReplicas, "<i>"
// for server i of the deployment epochDepVar (encodeDep's form).
const (
	epochServerVar = "QP_EPOCH_SERVER"
	epochDepVar    = "QP_EPOCH_DEP"
)

// TestEpochSummaryFewReplicas runs a key-value store replicated by QuePaxa with 1, 2 and 3 replicas,
// each replica a process of its own started as replica/main.go starts it (leader mode 2, the
// resident key-value store, keys of 8 bytes), and one client that sends puts and gets of 8-byte
// keys to every replica's proxy. No replica may end: a replica that panics fails the test.
//
// With 1 or 2 replicas the proxy, at the first slot of each epoch from epoch 2N on, proposes the
// leader sequence ("Epoch1", "Epoch1,2") as a batch and executes it once decided like a client
// command, slicing its 8-byte key out of a 6- or 8-byte string: slice bounds out of range. With 3
// replicas the summary ("Epoch1,2,3") is long enough to read as a get, and the run passes.
func TestEpochSummaryFewReplicas(t *testing.T) {
	if node := os.Getenv(epochServerVar); node != "" {
		d := decodeDep(os.Getenv(epochDepVar))
		var i uint64
		fmt.Sscan(node, &i)
		ch := make(chan Conf, 1)
		go awaitConf(d.Servers[i].Conf, uint64(len(d.Servers)), ch)
		runReplica(d, <-ch, i)
		select {}
	}
	for _, n := range []uint64{1, 2, 3} {
		t.Run(fmt.Sprintf("replicas=%d", n), func(t *testing.T) {
			d := randomDeployment(n, 1, true)
			type exit struct {
				i   uint64
				err error
				out string
			}
			exited := make(chan exit, n)
			for i := uint64(0); i < n; i++ {
				cmd := exec.Command(os.Args[0], "-test.run=^TestEpochSummaryFewReplicas$")
				cmd.Env = append(os.Environ(), fmt.Sprintf("%s=%d", epochServerVar, i), epochDepVar+"="+encodeDep(d))
				var out bytes.Buffer
				cmd.Stdout = io.Discard
				cmd.Stderr = &out
				if err := cmd.Start(); err != nil {
					t.Fatal(err)
				}
				defer cmd.Process.Kill()
				go func(i uint64) {
					err := cmd.Wait()
					exited <- exit{i, err, out.String()}
				}(i)
			}
			// epochs of 1 slot, a pipeline of 1: the epoch summary is proposed from slot 2N on
			go Configure(d, Conf{N: n, ServerMode: 0, Pipeline: 1, Epoch: 1, TimeoutUs: 5000})
			s := newClient(d, 0, false)
			answered := 0
			for j := uint64(0); j < K; j++ {
				if o := Op(s, Gen(0, j)); !o.Unknown {
					answered++
				}
				select {
				case e := <-exited:
					t.Fatalf("%d replicas: replica %d ended after %d operations (%v):\n%s",
						n, e.i+1, j+1, e.err, panicLines(e.out))
				default:
				}
			}
			time.Sleep(time.Second)
			select {
			case e := <-exited:
				t.Fatalf("%d replicas: replica %d ended (%v):\n%s", n, e.i+1, e.err, panicLines(e.out))
			default:
			}
			t.Logf("%d replicas: %d of %d operations answered, no replica ended", n, answered, K)
		})
	}
}

// panicLines is the panic message and the first frames of a replica's standard error.
func panicLines(out string) string {
	if k := bytes.Index([]byte(out), []byte("panic:")); k >= 0 {
		out = out[k:]
	}
	lines := bytes.SplitN([]byte(out), []byte("\n"), 12)
	if len(lines) > 11 {
		lines = lines[:11]
	}
	return string(bytes.Join(lines, []byte("\n")))
}
