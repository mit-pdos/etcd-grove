package newstream

import (
	"context"
	"fmt"
	"io"
	"strings"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// TestSnapshotEnd checks the whole intercepted result at the server-streaming
// descriptor used by the proposed EOF rule. The custom OK errors are
// transport controls outside srvErrOk. The wrapped case shows why checking
// only the outer type of a non-nil error would be insufficient.
func TestSnapshotEnd(t *testing.T) {
	desc := grpc.StreamDesc{ServerStreams: true}
	for _, tc := range []struct {
		name  string
		count int
		code  codes.Code
	}{
		{"skip", 0, codes.OK},
		{"empty-ok-error", 0, codes.OK},
		{"request-error", 0, codes.ResourceExhausted},
		{"request-error-then-ok", 0, codes.ResourceExhausted},
		{"append", 2, codes.OK},
		{"error", 1, codes.Aborted},
		{"ok-error", 1, codes.OK},
		{"wrapped-ok-error", 1, codes.OK},
		{"failed-send", 1, codes.ResourceExhausted},
		{"failed-receive", 1, codes.ResourceExhausted},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ic := func(srv any, ss grpc.ServerStream, _ *grpc.StreamServerInfo, h grpc.StreamHandler) error {
				switch tc.name {
				case "skip":
					return nil
				case "empty-ok-error":
					return okErr{}
				case "request-error", "request-error-then-ok":
					err := ss.RecvMsg(new(wrapperspb.StringValue))
					if status.Code(err) != codes.ResourceExhausted {
						t.Errorf("request receive returned %v", err)
					}
					if tc.name == "request-error" {
						return err
					}
					// An OK return cannot replace the status from RecvMsg.
					return okErr{}
				}
				if err := h(srv, ss); err != nil {
					return err
				}
				switch tc.name {
				case "append":
					return ss.SendMsg(wrapperspb.String("1"))
				case "error":
					return status.Error(codes.Aborted, "after the response")
				case "ok-error":
					return okErr{}
				case "wrapped-ok-error":
					return fmt.Errorf("wrapped: %w", okErr{})
				case "failed-send", "failed-receive":
					err := ss.SendMsg(wrapperspb.String(strings.Repeat("x", 100)))
					if tc.name == "failed-send" && status.Code(err) != codes.ResourceExhausted {
						t.Errorf("oversize send returned %v", err)
					}
					// Deliberately swallow a failed send. Its status has already won.
				}
				return nil
			}
			opts := []grpc.ServerOption{grpc.StreamInterceptor(ic)}
			if strings.HasPrefix(tc.name, "request-error") {
				opts = append(opts, grpc.MaxRecvMsgSize(1))
			}
			if tc.name == "failed-send" {
				opts = append(opts, grpc.MaxSendMsgSize(16))
			}
			_, a := start(t, desc, func(_ any, ss grpc.ServerStream) error { return sendN(ss, 1) }, opts...)
			ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
			defer cancel()
			cs, err := dial(t, a).NewStream(ctx, &desc, "/S/B", grpc.MaxCallRecvMsgSize(16))
			if err != nil {
				t.Fatal(err)
			}
			if err := cs.SendMsg(wrapperspb.String("request")); err != nil {
				t.Fatal(err)
			}
			n, err := recvAll(t, cs)
			if n != tc.count || (err == io.EOF) != (tc.code == codes.OK) ||
				(err != io.EOF && status.Code(err) != tc.code) {
				t.Fatalf("%d responses then %v", n, err)
			}
			if err == io.EOF {
				if err := cs.RecvMsg(new(wrapperspb.StringValue)); err != io.EOF {
					t.Fatalf("repeated receive returned %v", err)
				}
			}
		})
	}
}

// The server holds the run open after one response. A concurrent client
// method may terminate it, but the client must never see successful EOF
// before the second response.
func TestSnapshotEndConcurrent(t *testing.T) {
	desc := grpc.StreamDesc{ServerStreams: true}
	for _, op := range []string{"cancel", "close-send", "send", "send-again"} {
		t.Run(op, func(t *testing.T) {
			release := make(chan struct{})
			_, a := start(t, desc, func(_ any, ss grpc.ServerStream) error {
				if err := sendN(ss, 1); err != nil {
					return err
				}
				select {
				case <-ss.Context().Done():
					return ss.Context().Err()
				case <-release:
					return ss.SendMsg(wrapperspb.String("1"))
				}
			})
			ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
			defer cancel()
			cs, err := dial(t, a).NewStream(ctx, &desc, "/S/B")
			if err != nil {
				t.Fatal(err)
			}
			if op == "send-again" {
				if err := cs.SendMsg(wrapperspb.String("first")); err != nil {
					t.Fatal(err)
				}
			}
			m := new(wrapperspb.StringValue)
			if err := cs.RecvMsg(m); err != nil || m.Value != "0" {
				t.Fatalf("first response %q, %v", m.Value, err)
			}
			result := make(chan error, 1)
			go func() { result <- cs.RecvMsg(m) }()
			_ = cs.Context()
			switch op {
			case "cancel":
				cancel()
			case "send-again":
				if err := cs.SendMsg(wrapperspb.String("second")); status.Code(err) != codes.Internal {
					t.Fatalf("repeated send returned %v", err)
				}
			case "close-send":
				err = cs.CloseSend()
				close(release)
			case "send":
				err = cs.SendMsg(wrapperspb.String("first"))
				close(release)
			}
			if err != nil {
				t.Fatal(err)
			}
			err = <-result
			switch op {
			case "cancel":
				if status.Code(err) != codes.Canceled {
					t.Fatalf("after cancellation got %v", err)
				}
			case "send-again":
				if status.Code(err) != codes.Internal {
					t.Fatalf("after repeated send got %v", err)
				}
			default:
				if err != nil || m.Value != "1" {
					t.Fatalf("second response %q, %v", m.Value, err)
				}
				if err := cs.RecvMsg(m); err != io.EOF {
					t.Fatalf("end returned %v", err)
				}
			}
		})
	}
}

// A run may keep its send token and still leave a receiver outstanding.
// A missing request causes that receiver to try writing Internal, racing
// the normal status after the second send. Only the latter can give EOF.
func TestSnapshotEndServerReceive(t *testing.T) {
	desc := grpc.StreamDesc{ServerStreams: true}
	release := make(chan struct{})
	receiver := make(chan error, 1)
	_, a := start(t, desc, func(_ any, ss grpc.ServerStream) error {
		if err := sendN(ss, 1); err != nil {
			return err
		}
		go func() { receiver <- ss.RecvMsg(new(wrapperspb.StringValue)) }()
		select {
		case <-ss.Context().Done():
			return nil
		case <-release:
			_ = ss.SendMsg(wrapperspb.String("1"))
			return nil
		}
	})
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	cs, err := dial(t, a).NewStream(ctx, &desc, "/S/B")
	if err != nil {
		t.Fatal(err)
	}
	m := new(wrapperspb.StringValue)
	if err := cs.RecvMsg(m); err != nil || m.Value != "0" {
		t.Fatalf("first response %q, %v", m.Value, err)
	}
	if err := cs.CloseSend(); err != nil {
		t.Fatal(err)
	}
	close(release)
	err = cs.RecvMsg(m)
	if err == nil {
		if m.Value != "1" {
			t.Fatalf("second response %q", m.Value)
		}
		err = cs.RecvMsg(m)
		if err == io.EOF {
			err = nil
		}
	}
	if err != nil && status.Code(err) != codes.Internal {
		t.Fatalf("unexpected end %v", err)
	}
	select {
	case err := <-receiver:
		if code := status.Code(err); code != codes.Internal && code != codes.Canceled {
			t.Fatalf("server receive returned %v", err)
		}
	case <-ctx.Done():
		t.Fatal(ctx.Err())
	}
}
