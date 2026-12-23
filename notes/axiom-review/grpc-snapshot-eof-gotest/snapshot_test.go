package snapshotreview

import (
	"context"
	"encoding/binary"
	"errors"
	"flag"
	"fmt"
	"io"
	"math/rand"
	"net"
	"sync/atomic"
	"testing"
	"time"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/grpc/test/bufconn"
	"google.golang.org/protobuf/proto"
)

var (
	trials = flag.Int("trials", 500, "number of local snapshot streams")
	seed   = flag.Int64("seed", 102, "seed for response counts, sizes, and byte budgets")
)

// The server and client run over bufconn only. This proxy relays bytes in
// both directions, but closes both ends after forwarding a chosen number
// of bytes from the first handler onwards. Reconnects pass through uncut.
type proxy struct {
	listener *bufconn.Listener
	started  atomic.Bool
	dialed   atomic.Bool
	cut      atomic.Bool
	budget   int
}

func (p *proxy) dial(ctx context.Context, _ string) (net.Conn, error) {
	upstream, err := p.listener.DialContext(ctx)
	if err != nil || p.dialed.Swap(true) || p.budget < 0 {
		return upstream, err
	}
	client, downstream := net.Pipe()
	go func() {
		defer upstream.Close()
		io.Copy(upstream, downstream)
	}()
	go func() {
		defer downstream.Close()
		defer upstream.Close()
		b := make([]byte, 32768)
		left := p.budget
		for {
			n, err := upstream.Read(b)
			active := p.started.Load()
			if active {
				n = min(left, n)
				left -= n
			}
			if n > 0 {
				if _, werr := downstream.Write(b[:n]); werr != nil {
					return
				}
			}
			if active && left == 0 {
				p.cut.Store(true)
				return
			}
			if err != nil {
				return
			}
		}
	}()
	return client, nil
}

type completion struct {
	attempt uint32
	sent    int
	err     error
}

type server struct {
	pb.UnimplementedMaintenanceServer
	proxy       *proxy
	count, size int
	attempts    atomic.Uint32
	done        chan completion
}

// Every response identifies both a handler invocation and its position.
// Detect duplicated, reordered and mixed attempts as well as missing data.
func (s *server) response(attempt uint32, i int) *pb.SnapshotResponse {
	blob := make([]byte, s.size)
	binary.BigEndian.PutUint32(blob, attempt)
	binary.BigEndian.PutUint32(blob[4:], uint32(i))
	return &pb.SnapshotResponse{Blob: blob, RemainingBytes: uint64((s.count - i - 1) * s.size)}
}

func (s *server) Snapshot(_ *pb.SnapshotRequest, stream pb.Maintenance_SnapshotServer) (err error) {
	attempt := s.attempts.Add(1)
	s.proxy.started.Store(true)
	sent := 0
	defer func() { s.done <- completion{attempt, sent, err} }()
	for i := 0; i < s.count; i++ {
		if err = stream.Send(s.response(attempt, i)); err != nil {
			return err
		}
		sent++
	}
	return nil
}

// Observe the exact typed Recv results above the retry interceptor.
// SnapshotWithVersion enables stream retries and RetryMaintenanceClient
// supplies the repeatable policy. Calling the raw pb stub would omit both.
type observer struct {
	pb.MaintenanceClient
	received []*pb.SnapshotResponse
	terminal error
}

type streamObserver struct {
	pb.Maintenance_SnapshotClient
	observer *observer
}

func (o *observer) Snapshot(ctx context.Context, req *pb.SnapshotRequest, opts ...grpc.CallOption) (pb.Maintenance_SnapshotClient, error) {
	stream, err := o.MaintenanceClient.Snapshot(ctx, req, opts...)
	if err != nil {
		return nil, err
	}
	return &streamObserver{stream, o}, nil
}

func (s *streamObserver) Recv() (*pb.SnapshotResponse, error) {
	msg, err := s.Maintenance_SnapshotClient.Recv()
	if err == nil {
		s.observer.received = append(s.observer.received, msg)
	} else {
		s.observer.terminal = err
	}
	return msg, err
}

type totals struct {
	cuts, replays, bareReplayEOF, fullEOF, interrupted, partial, partialAfterNormal int
}

func trial(ctx context.Context, count, size, budget int, stats *totals) error {
	listener := bufconn.Listen(128 << 10)
	defer listener.Close()
	p := &proxy{listener: listener, budget: budget}
	srv := &server{proxy: p, count: count, size: size, done: make(chan completion, 4)}
	g := grpc.NewServer()
	pb.RegisterMaintenanceServer(g, srv)
	go g.Serve(listener)
	defer g.Stop()
	ctx, cancel := context.WithTimeout(ctx, 5*time.Second)
	defer cancel()
	var attempts atomic.Int32
	// This interceptor sits inside etcd's retry loop and counts actual stream creations.
	counter := func(ctx context.Context, desc *grpc.StreamDesc, cc *grpc.ClientConn, method string, next grpc.Streamer, opts ...grpc.CallOption) (grpc.ClientStream, error) {
		attempts.Add(1)
		return next(ctx, desc, cc, method, opts...)
	}
	c, err := clientv3.New(clientv3.Config{
		// The custom dialer uses the in-process listener for every endpoint.
		Endpoints:          []string{"127.0.0.1:1"},
		Logger:             zap.NewNop(),
		BackoffWaitBetween: time.Millisecond,
		DialOptions:        []grpc.DialOption{grpc.WithContextDialer(p.dial), grpc.WithChainStreamInterceptor(counter)},
	})
	if err != nil {
		return err
	}
	defer c.Close()
	o := &observer{MaintenanceClient: clientv3.RetryMaintenanceClient(c, c.ActiveConnection())}
	api := clientv3.NewMaintenanceFromMaintenanceClient(o, c)
	response, err := api.SnapshotWithVersion(ctx)
	if err == nil {
		// Drain the public API, including its final read. Closing the writer
		// in the client's copy loop orders our inspection of the Recv trace.
		_, err = io.Copy(io.Discard, response.Snapshot)
		response.Snapshot.Close()
	}
	if ctx.Err() != nil {
		return ctx.Err()
	}
	if o.terminal == nil {
		return fmt.Errorf("no terminal Recv, client error %v", err)
	}
	if p.cut.Load() {
		stats.cuts++
	}
	replay := attempts.Load() > 1
	if replay {
		stats.replays++
	}
	n := len(o.received)
	if n == 0 {
		if errors.Is(o.terminal, io.EOF) {
			if !replay {
				return fmt.Errorf("bare EOF without replay for nonempty stream")
			}
			stats.bareReplayEOF++
			return nil
		}
		return fmt.Errorf("stream failed before any response: %v", o.terminal)
	}
	if n > count || len(o.received[0].Blob) < 8 {
		return fmt.Errorf("invalid response sequence of length %d", n)
	}
	id := binary.BigEndian.Uint32(o.received[0].Blob)
	for i, msg := range o.received {
		if !proto.Equal(msg, srv.response(id, i)) {
			return fmt.Errorf("mismatched response %d of attempt %d", i, id)
		}
	}
	for {
		select {
		case <-ctx.Done():
			return ctx.Err()
		case result := <-srv.done:
			if result.attempt != id {
				continue
			}
			if errors.Is(o.terminal, io.EOF) {
				if result.err != nil || n != result.sent || n != count {
					return fmt.Errorf("short or erroneous EOF: attempt=%d received=%d sent=%d handler=%v", id, n, result.sent, result.err)
				}
				stats.fullEOF++
			} else {
				if !p.cut.Load() {
					return fmt.Errorf("uncut stream failed: %v", o.terminal)
				}
				if n > result.sent {
					return fmt.Errorf("received %d but handler sent %d", n, result.sent)
				}
				stats.interrupted++
				if n < count {
					stats.partial++
				}
				if result.err == nil && n < result.sent {
					stats.partialAfterNormal++
				}
			}
			return nil
		}
	}
}

func TestSnapshotEOF(t *testing.T) {
	if grpc.Version != "1.84.0" {
		t.Fatalf("expected grpc-go v1.84.0, got %s", grpc.Version)
	}
	if *trials < 20 {
		t.Fatal("run at least 20 trials to exercise controls and cuts")
	}
	rng := rand.New(rand.NewSource(*seed))
	var stats totals
	for i := 0; i < *trials; i++ {
		count := 1 + rng.Intn(32)
		size := []int{512, 4096, 17000}[rng.Intn(3)]
		budget := -1
		switch i % 5 {
		case 1:
			budget = 0 // force a retry before delivery
		case 2:
			count = max(count, 3)
			budget = size + 256 // deliver a prefix
		case 3:
			budget = rng.Intn(count * size)
		case 4:
			budget = count*size + rng.Intn(count*32+300) // near final data and trailers
		}
		if err := trial(t.Context(), count, size, budget, &stats); err != nil {
			t.Fatalf("seed=%d trial=%d messages=%d size=%d budget=%d: %v", *seed, i, count, size, budget, err)
		}
	}
	t.Logf("grpc=%s seed=%d trials=%d %+v", grpc.Version, *seed, *trials, stats)
	if stats.cuts == 0 || stats.replays == 0 || stats.fullEOF == 0 || stats.partial == 0 || stats.partialAfterNormal == 0 {
		t.Fatal("missing coverage of a required transport outcome")
	}
}
