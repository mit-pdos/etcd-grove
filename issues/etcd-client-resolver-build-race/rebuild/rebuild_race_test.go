package resolver

// Copy into client/v3/internal/resolver (an internal test of the package: it calls Build directly,
// as grpc does, with a stand-in for grpc's resolver.ClientConn).

import (
	"sync"
	"testing"

	"google.golang.org/grpc/resolver"
	"google.golang.org/grpc/serviceconfig"
)

// fakeCC stands for grpc's resolver wrapper (ccResolverWrapper): it accepts every state and parses
// every service config.
type fakeCC struct{ resolver.ClientConn }

func (fakeCC) UpdateState(resolver.State) error { return nil }
func (fakeCC) ParseServiceConfig(string) *serviceconfig.ParseResult {
	return &serviceconfig.ParseResult{}
}

// TestSetEndpointsRacesRebuild: grpc builds the client's resolver, closes it when the channel enters
// idle mode (Close does not clear the manual resolver's cc), and builds it again when the next RPC
// wakes the channel, on its serializer goroutine. A SetEndpoints concurrent with that rebuild sends
// its state to the old cc through manual.Resolver.UpdateState, which writes lastSeenState under the
// manual resolver's mutex (manual.go:113), while Build's InitialState writes lastSeenState without
// it (manual.go:74). Run with -race.
func TestSetEndpointsRacesRebuild(t *testing.T) {
	r := New("127.0.0.1:1")
	res, err := r.Build(resolver.Target{}, fakeCC{}, resolver.BuildOptions{})
	if err != nil {
		t.Fatal(err)
	}
	res.Close() // the channel enters idle mode
	var wg sync.WaitGroup
	wg.Add(1)
	go func() { // grpc's serializer: the channel exits idle mode
		defer wg.Done()
		r.Build(resolver.Target{}, fakeCC{}, resolver.BuildOptions{})
	}()
	r.SetEndpoints([]string{"127.0.0.1:2"}) // the client: SetEndpoints, or auto-sync
	wg.Wait()
}
