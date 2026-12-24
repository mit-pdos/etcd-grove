// A receive after a message over the receive limit (models/grpc/model_transport.go, readUnread).
// grpc-go v1.84.0 refuses the message after reading its 5-byte header only (rpc_util.go:796-798), so
// the next receive parses the refused payload as a header and a message: the receiver gets a message
// the peer never sent.
package grpcdifftest_test

import (
	"context"
	"fmt"
	"io"
	"net"
	"os"
	"slices"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// refusedMsg is 15 bytes encoded, over the tests' limit of 10: 0a 0d "xxx", which read as a header is
// a message of 0x0d787878 bytes, refused too, then a whole message holding StringValue{"bad"}.
const refusedMsg = "xxx" + "\x00\x00\x00\x00\x05" + "\x0a\x03bad"

const (
	tooLarge   = `ResourceExhausted "grpc: received message larger than max (15 vs. 10)"`
	tooLarge2  = `ResourceExhausted "grpc: received message larger than max (225998968 vs. 10)"`
	smuggled   = `message "bad"`
	unexpected = `Internal "unexpected EOF"`
)

// receives calls recv n times and describes each result.
func receives(n int, recv func(any) error) []string {
	var got []string
	for i := 0; i < n; i++ {
		in := new(wrapperspb.StringValue)
		if err := recv(in); err == nil {
			got = append(got, fmt.Sprintf("message %q", in.Value))
		} else if st, ok := status.FromError(err); ok {
			got = append(got, fmt.Sprintf("%v %q", st.Code(), st.Message()))
		} else {
			got = append(got, "error "+err.Error())
		}
	}
	return got
}

func refusedService(unary func(dec func(any) error) (any, error), stream grpc.StreamHandler) *grpc.ServiceDesc {
	return &grpc.ServiceDesc{ServiceName: "Refused", HandlerType: (*any)(nil),
		Methods: []grpc.MethodDesc{{MethodName: "Unary",
			Handler: func(_ any, _ context.Context, dec func(any) error, _ grpc.UnaryServerInterceptor) (any, error) {
				return unary(dec)
			}}},
		Streams: []grpc.StreamDesc{{StreamName: "Bidi", Handler: stream, ClientStreams: true, ServerStreams: true}}}
}

// TestRefusedUnary: a unary handler that calls dec again. The third dec decodes the smuggled message;
// then it reads on for the end of the stream, which races with the stream's end by the first failure
// (Canceled), so either outcome is allowed. grpc-go must show the smuggled one in some run.
//
// With the model's choices random the server may refuse a stream, which the client retries once
// (transparently): a second refusal ends the call with Unavailable, or with a bare io.EOF if it arrives
// before the request is written again. That is grpc-go's behavior (retryLocked returns the replayed
// SendMsg's io.EOF as it is: nonissues/grpc-transparent-retry-spurious-eof.md, grpc/grpc-go#9443), which
// the model keeps; no handler ran. The real server of this test refuses no stream.
func TestRefusedUnary(t *testing.T) {
	decs := make(chan []string, 1)
	srv := grpc.NewServer(grpc.MaxRecvMsgSize(10))
	srv.RegisterService(refusedService(func(dec func(any) error) (any, error) {
		decs <- receives(3, dec)
		return nil, status.Error(codes.Aborted, "refused")
	}, nil), struct{}{})
	cc := refusedDial(t, srv)
	random := model && os.Getenv("GRPC_MODEL_CHOOSE") == "random"
	seen, eofs := 0, 0
	for i := 0; i < 200; i++ {
		ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
		err := cc.Invoke(ctx, "/Refused/Unary", wrapperspb.String(refusedMsg), new(wrapperspb.StringValue))
		cancel()
		if random && (err == io.EOF || status.Code(err) == codes.Unavailable) {
			if err == io.EOF {
				eofs++
			}
			continue // refused twice: no handler ran (one that did would leave its decs to the next call)
		}
		// the first failure's status ends the call, before the handler returns
		wantStatus(t, err, codes.ResourceExhausted, "grpc: received message larger than max (15 vs. 10)")
		got := <-decs
		if got[0] != tooLarge {
			t.Fatalf("dec: %q", got)
		}
		switch {
		case got[1] == tooLarge2 && got[2] == smuggled:
			seen++
		case (got[1] == tooLarge2 || got[1] == canceledText) && got[2] == canceledText:
		default:
			t.Fatalf("dec: %q", got)
		}
	}
	t.Logf("%d of 200 calls decoded a message never sent; %d ended with a bare io.EOF", seen, eofs)
	if seen == 0 {
		t.Fatal("the smuggled message was never decoded")
	}
}

const canceledText = `Canceled "context canceled"`

// TestRefusedServerStream: the server's stream receives again after the refused message. The two next
// receives read what is left of it. The first failure ends the stream (serverStream.RecvMsg writes its
// status), so the client's next message, and then its end, race with that (Canceled). If the client
// learns of the stream's end first, its second SendMsg returns io.EOF (grpc.ClientStream) and sends
// nothing: the server must then see neither the message nor the client's end, and the client's RecvMsg
// returns the status.
func TestRefusedServerStream(t *testing.T) {
	done := make(chan []string, 1)
	srv := grpc.NewServer(grpc.MaxRecvMsgSize(10))
	srv.RegisterService(refusedService(nil, func(_ any, ss grpc.ServerStream) error {
		done <- receives(5, ss.RecvMsg)
		return nil
	}), struct{}{})
	cs := refusedStream(t, srv)
	if err := cs.SendMsg(wrapperspb.String(refusedMsg)); err != nil {
		t.Fatal(err)
	}
	err := cs.SendMsg(wrapperspb.String("ok"))
	if err != nil && err != io.EOF {
		t.Fatal(err)
	}
	sent := err == nil
	t.Logf("second message sent: %v", sent)
	if err := cs.CloseSend(); err != nil {
		t.Fatal(err)
	}
	got := <-done
	if want := []string{tooLarge, tooLarge2, smuggled}; !slices.Equal(got[:3], want) {
		t.Fatalf("got  %q\nwant %q", got, want)
	}
	for i, want := range []string{`message "ok"`, "error EOF"} {
		if g := got[3+i]; g != canceledText && (!sent || g != want) {
			t.Fatalf("got  %q (second message sent: %v)", got, sent)
		}
	}
	if !sent {
		if got := receives(1, cs.RecvMsg); got[0] != tooLarge {
			t.Fatalf("the client's status: %q", got)
		}
	}
}

// TestRefusedPartial: the refused payload ends inside what the next receives take for a header, or for
// a message, also across the next message's bytes; an unexpected end is returned from then on.
func TestRefusedPartial(t *testing.T) {
	// "abcdefghijk" is 0a 0b "abc" "defgh" "ijk": the header 'd' is a length over the limit, and 'ijk'
	// is cut by the end, or completed by the next message's header.
	header := func(b string) string {
		return fmt.Sprintf(`ResourceExhausted "grpc: received message larger than max (%d vs. 10)"`,
			uint32(b[1])<<24|uint32(b[2])<<16|uint32(b[3])<<8|uint32(b[4]))
	}
	first := `ResourceExhausted "grpc: received message larger than max (13 vs. 10)"`
	for _, tc := range []struct {
		name string
		send []string
		want []string
	}{
		{"header cut by the end", []string{"abcdefghijk"},
			[]string{first, header("\x0a\x0babc"), header("defgh"), unexpected, unexpected}},
		{"header across messages", []string{"abcdefghijk", "zz"},
			[]string{first, header("\x0a\x0babc"), header("defgh"), header("ijk\x00\x00"), header("\x00\x00\x04\x0a\x02"), unexpected}},
		{"message cut by the end", []string{"abc\x00\x00\x00\x00\x09\x0a\x07q"},
			[]string{first, header("\x0a\x0babc"), unexpected, unexpected}},
		{"message across messages", []string{"abc\x00\x00\x00\x00\x0a\x0a\x08q", "zz"},
			[]string{first, header("\x0a\x0babc"), `message "q\x00\x00\x00\x00\x04\n\x02"`}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			srv := grpc.NewServer()
			srv.RegisterService(refusedService(nil, func(_ any, ss grpc.ServerStream) error {
				for _, m := range tc.send {
					if err := ss.SendMsg(wrapperspb.String(m)); err != nil {
						return err
					}
				}
				return nil
			}), struct{}{})
			cs := refusedStream(t, srv, grpc.MaxCallRecvMsgSize(10))
			time.Sleep(200 * time.Millisecond) // the messages and the end are queued: the first failure ends the stream
			if got := receives(len(tc.want), cs.RecvMsg); !slices.Equal(got, tc.want) {
				t.Fatalf("got  %q\nwant %q", got, tc.want)
			}
		})
	}
}

// TestRefusedClientStream: the client's stream receives again after the refused message.
func TestRefusedClientStream(t *testing.T) {
	srv := grpc.NewServer()
	srv.RegisterService(refusedService(nil, func(_ any, ss grpc.ServerStream) error {
		return ss.SendMsg(wrapperspb.String(refusedMsg))
	}), struct{}{})
	cs := refusedStream(t, srv, grpc.MaxCallRecvMsgSize(10))
	want := []string{tooLarge, tooLarge2, smuggled}
	if got := receives(3, cs.RecvMsg); !slices.Equal(got, want) {
		t.Fatalf("got  %q\nwant %q", got, want)
	}
}

// sameCompressor is a compressor that changes nothing: a message sent with it is marked compressed (flag
// 1), and its bytes, which the refused payload's reader takes for a header and a message, are known. It is
// set by connection and server: a registered one would change every test's headers.
type sameCompressor struct{}

func (sameCompressor) Type() string                   { return "same" }
func (sameCompressor) Do(w io.Writer, p []byte) error { _, err := w.Write(p); return err }

type sameDecompressor struct{}

func (sameDecompressor) Type() string                   { return "same" }
func (sameDecompressor) Do(r io.Reader) ([]byte, error) { return io.ReadAll(r) }

// TestRefusedFormat: what the refused payload is taken for says it is compressed, or in an unknown
// format.
func TestRefusedFormat(t *testing.T) {
	refusedFormats(t, map[string]string{
		"\x01": `Internal "grpc: compressed flag set with identity or empty encoding"`,
		"\x02": `Internal "grpc: received unexpected payload format 2"`,
	}, nil)
}

// TestRefusedCompressed: the refused message is itself compressed. Only against grpc-go: the model has
// no compression, a call with a compressor is stuck (models/README.md, "Not modelled: stuck").
func TestRefusedCompressed(t *testing.T) {
	if model {
		t.Skip("the model has no compression")
	}
	refusedFormats(t, map[string]string{
		"\x00": smuggled,
		"\x01": smuggled,
		"\x02": `Internal "grpc: received unexpected payload format 2"`,
	}, []grpc.ServerOption{grpc.RPCDecompressor(sameDecompressor{})}, grpc.WithCompressor(sameCompressor{}))
}

// refusedFormats sends a server, for each flag, refusedMsg with that flag in the inner message's header,
// and checks the third receive.
func refusedFormats(t *testing.T, third map[string]string, so []grpc.ServerOption, co ...grpc.DialOption) {
	for flag, want3 := range third {
		t.Run(fmt.Sprintf("%x", flag), func(t *testing.T) {
			done := make(chan []string, 1)
			srv := grpc.NewServer(append(so, grpc.MaxRecvMsgSize(10))...)
			srv.RegisterService(refusedService(nil, func(_ any, ss grpc.ServerStream) error {
				done <- receives(3, ss.RecvMsg)
				return nil
			}), struct{}{})
			cs := refusedStreamOn(t, refusedDial(t, srv, co...))
			if err := cs.SendMsg(wrapperspb.String("xxx" + flag + refusedMsg[4:])); err != nil {
				t.Fatal(err)
			}
			want := []string{tooLarge, tooLarge2, want3}
			if got := <-done; !slices.Equal(got, want) {
				t.Fatalf("got  %q\nwant %q", got, want)
			}
		})
	}
}

func refusedDial(t *testing.T, srv *grpc.Server, opts ...grpc.DialOption) *grpc.ClientConn {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	go srv.Serve(l)
	t.Cleanup(srv.Stop)
	cc, _ := dialOpts(t, l.Addr().String(), opts...)
	return cc
}

func refusedStream(t *testing.T, srv *grpc.Server, opts ...grpc.CallOption) grpc.ClientStream {
	t.Helper()
	return refusedStreamOn(t, refusedDial(t, srv), opts...)
}

func refusedStreamOn(t *testing.T, cc *grpc.ClientConn, opts ...grpc.CallOption) grpc.ClientStream {
	t.Helper()
	cs, err := cc.NewStream(ctx5(t),
		&grpc.StreamDesc{StreamName: "Bidi", ClientStreams: true, ServerStreams: true}, "/Refused/Bidi", opts...)
	if err != nil {
		t.Fatal(err)
	}
	return cs
}
