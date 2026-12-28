package client

import (
	"context"
	"errors"
	"strconv"
	"sync"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/concurrency"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The stm workload's accounts, and what an account holds before a transfer first writes it.
const (
	stmAccounts = 4
	stmInitial  = 100
)

// stmCount is what the loops did: puts of transfers that returned success; and, for the Result's note, runs
// of the transfers' function (more than one per transfer after a conflict) and audits that read the accounts.
type stmCount struct {
	mu     sync.Mutex
	puts   int64
	runs   int
	audits int
}

// RunSTM is the stm workload (Lean: Workload.stm): concurrent loops that move money between accounts,
// keys under stmPrefix, each transfer one transaction of etcd's client/v3/concurrency STM. After each
// transfer the loop reads the accounts (stmAudit). An account whose key is absent holds stmInitial, so
// no step has to create the accounts, and accounts left by an earlier run are as good as new ones.
func RunSTM(eps []string, loops int, rounds int) Result {
	cli, err := newClient(eps)
	if err != nil {
		return ended("stm: the client failed to connect")
	}
	defer cli.Close()
	cnt := &stmCount{}
	var wg sync.WaitGroup
	for l := 0; l < loops; l++ {
		wg.Add(1)
		go func() {
			for r := 0; r < rounds; r++ {
				stmTransfer(cli, pickInt(stmAccounts), pickInt(stmAccounts), cnt)
				stmAudit(cli, cnt)
			}
			wg.Done()
		}()
	}
	wg.Wait()
	cnt.mu.Lock()
	defer cnt.mu.Unlock()
	if cnt.audits == 0 {
		return ended("stm: no audit read the accounts")
	}
	return Result{Checked: true, Note: "puts " + strconv.FormatInt(cnt.puts, 10) +
		", runs " + strconv.Itoa(cnt.runs) + ", audits " + strconv.Itoa(cnt.audits)}
}

func stmKey(i int) string { return stmPrefix + strconv.Itoa(i) }

// stmBalance is the balance v says ("", what the STM's Get returns for an absent key, is stmInitial).
func stmBalance(v string) (int, error) {
	if v == "" {
		return stmInitial, nil
	}
	n, err := strconv.Atoi(v)
	if err == nil && (n < 0 || n > stmAccounts*stmInitial) {
		return 0, errors.New("no account can hold this")
	}
	return n, err
}

// stmTransfer moves a random part of account from's balance to account to (perhaps the same one: the
// second Get then returns the first Put's value), at a random isolation level but ReadCommitted, the one
// level whose commit does not check that what it read is still current. After an error the transfer may
// or may not have committed, so it is not counted.
func stmTransfer(cli *clientv3.Client, from int, to int, cnt *stmCount) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	_, err := concurrency.NewSTM(cli, func(s concurrency.STM) error {
		cnt.mu.Lock()
		cnt.runs++
		cnt.mu.Unlock()
		a, err := stmBalance(s.Get(stmKey(from)))
		if err != nil {
			return err
		}
		x := pickInt(a + 1)
		s.Put(stmKey(from), strconv.Itoa(a-x))
		b, err := stmBalance(s.Get(stmKey(to)))
		if err != nil {
			return err
		}
		s.Put(stmKey(to), strconv.Itoa(b+x))
		return nil
	}, concurrency.WithAbortContext(ctx),
		concurrency.WithIsolation(concurrency.Isolation(pickInt(int(concurrency.ReadCommitted)))))
	cnt.mu.Lock()
	defer cnt.mu.Unlock()
	if err == nil {
		cnt.puts++
		if from != to {
			cnt.puts++
		}
	}
}

// stmAudit reads every account at one revision. It panics unless each holds a balance, the total is what
// the accounts held at the start, and their keys were put at least as often as the transfers that had
// returned success before the read say (a key's Version counts its puts: no account is ever deleted).
func stmAudit(cli *clientv3.Client, cnt *stmCount) {
	cnt.mu.Lock()
	acked := cnt.puts
	cnt.mu.Unlock()
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	resp, err := cli.Get(ctx, stmPrefix, clientv3.WithPrefix())
	if err != nil {
		return
	}
	total := stmInitial * (stmAccounts - len(resp.Kvs))
	var puts int64
	for _, kv := range resp.Kvs {
		n, err := stmBalance(string(kv.Value))
		if err != nil {
			panic("dist stm: an account's value is not a balance")
		}
		total += n
		puts += kv.Version
	}
	if total != stmInitial*stmAccounts {
		panic("dist stm: transfers changed the accounts' total")
	}
	if puts < acked {
		panic("dist stm: a committed transfer is missing")
	}
	cnt.mu.Lock()
	cnt.audits++
	cnt.mu.Unlock()
}
