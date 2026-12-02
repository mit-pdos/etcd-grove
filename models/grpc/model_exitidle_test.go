package grpc

// The model's evidence for the trust-boundary axiom EtcdGrove.grpc.ClientConn.exitIdleMode.wp_proof
// (Proof/google_golang_org/grpc/ClientConn__exitIdleMode.lean): exitIdleMode on a NewClient
// connection that has not been closed returns nil when the resolver builder is grpc's passthrough
// with a non-empty endpoint (an explicit passthrough:/// target, or a scheme-less target with the
// default scheme passthrough, as DialContext dials), also when called again; it fails on an empty
// endpoint (the builder's error), and returns errConnClosing after Close, which the axiom's token
// (grpcConnFresh: nothing else holds the connection) excludes. grpc-go's side, where exitIdleMode is
// unexported, is examples/dsverify/quepaxa/examples/raxospb/dial_test.go (TestDialExitIdle), through
// Dial and DialContext, which return its error.
//
//   cd models/grpc && GOWORK=off go test -run TestExitIdleMode .

import (
	"strings"
	"testing"

	"google.golang.org/grpc/credentials/insecure"
)

func TestExitIdleMode(t *testing.T) {
	creds := WithTransportCredentials(insecure.NewCredentials())
	dials := []struct {
		target string
		opts   []DialOption
	}{
		{"passthrough:///127.0.0.1:1", []DialOption{creds}},
		{"127.0.0.1:1", []DialOption{withDefaultScheme("passthrough"), WithLocalDNSResolution(), creds}},
		{"10.255.255.1:9", []DialOption{withDefaultScheme("passthrough"), WithLocalDNSResolution(), WithInsecure()}},
	}
	for _, d := range dials {
		cc, err := NewClient(d.target, d.opts...)
		if err != nil {
			t.Fatalf("NewClient(%q): %v", d.target, err)
		}
		if err := cc.exitIdleMode(); err != nil {
			t.Fatalf("exitIdleMode(%q): %v", d.target, err)
		}
		if err := cc.exitIdleMode(); err != nil {
			t.Fatalf("exitIdleMode(%q), again: %v", d.target, err)
		}
		cc.Close()
		if err := cc.exitIdleMode(); err != errConnClosing {
			t.Fatalf("exitIdleMode(%q) after Close: %v, want errConnClosing", d.target, err)
		}
	}
	cc, err := NewClient("passthrough:///", creds)
	if err != nil {
		t.Fatalf("NewClient(passthrough:///): %v", err)
	}
	defer cc.Close()
	if err := cc.exitIdleMode(); err == nil || !strings.Contains(err.Error(), "received empty target") {
		t.Fatalf("exitIdleMode(passthrough:///): %v, want the empty-target error", err)
	}
}
