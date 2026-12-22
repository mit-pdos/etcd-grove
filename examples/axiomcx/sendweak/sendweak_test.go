package sendweak

import (
	"context"
	"fmt"
	"net"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
)

// NilHeader writes the reply's Header, nil and not nil in turn.
func NilHeader(resp *pb.AuthEnableResponse) {
	h := &pb.ResponseHeader{ClusterId: 1 << 60, MemberId: 1 << 60, Revision: 1 << 60, RaftTerm: 1 << 60}
	for i := 0; ; i++ {
		if i%2 == 0 {
			resp.Header = h
		} else {
			resp.Header = nil
		}
	}
}

// SizedHeader makes the reply's Header one of an empty and a long encoding in turn.
func SizedHeader(resp *pb.AuthEnableResponse) {
	small := &pb.ResponseHeader{}
	big := &pb.ResponseHeader{ClusterId: 1 << 60, MemberId: 1 << 60, Revision: 1 << 60, RaftTerm: 1 << 60}
	for i := 0; ; i++ {
		if i%2 == 0 {
			resp.Header = small
		} else {
			resp.Header = big
		}
	}
}

// SizedField changes the encoded size of the reply's one Header in place.
func SizedField(resp *pb.AuthEnableResponse) {
	h := &pb.ResponseHeader{}
	resp.Header = h
	for i := 0; ; i++ {
		if i%2 == 0 {
			h.ClusterId = 0
		} else {
			h.ClusterId = 1 << 60
		}
	}
}

// other is Server with another write (nil: none).
type other struct {
	pb.UnimplementedAuthServer
	write func(*pb.AuthEnableResponse)
}

func (s *other) AuthEnable(ctx context.Context, r *pb.AuthEnableRequest) (*pb.AuthEnableResponse, error) {
	resp := &pb.AuthEnableResponse{}
	if s.write != nil {
		go s.write(resp)
	}
	return resp, nil
}

var servers = map[string]pb.AuthServer{
	"none": &other{}, "whole": &Server{}, "nilheader": &other{write: NilHeader},
	"sizedheader": &other{write: SizedHeader}, "sizedfield": &other{write: SizedField},
}

// TestChild serves in this process and calls AuthEnable until the time is up or the process dies. Each call
// leaves a spinning goroutine, so a child makes few calls: at most 40.
func TestChild(t *testing.T) {
	kind := os.Getenv("SENDWEAK_KIND")
	if kind == "" {
		t.Skip("run by TestKinds")
	}
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer()
	pb.RegisterAuthServer(gs, servers[kind])
	go gs.Serve(l)
	cc, err := grpc.NewClient(l.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	cli := pb.NewAuthClient(cc)
	ok, errs := 0, map[string]int{}
	for i := 0; i < 40; i++ {
		ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
		_, err := cli.AuthEnable(ctx, &pb.AuthEnableRequest{})
		cancel()
		if err == nil {
			ok++
		} else {
			errs[status.Code(err).String()+": "+strings.Map(dropDigits, status.Convert(err).Message())]++
		}
	}
	fmt.Printf("RESULT ok=%d errs=%v\n", ok, errs)
	os.Exit(0) // not a clean stop: the writers never end
}

func dropDigits(r rune) rune {
	if r >= '0' && r <= '9' {
		return -1
	}
	return r
}

// TestKinds runs SENDWEAK_RUNS (default 5) children per kind of write and reports how each ended. It requires a
// panic of "whole" only, and none of "none".
func TestKinds(t *testing.T) {
	runs := 5
	if s := os.Getenv("SENDWEAK_RUNS"); s != "" {
		runs, _ = strconv.Atoi(s)
	}
	for _, kind := range []string{"none", "whole", "nilheader", "sizedheader", "sizedfield"} {
		ends := map[string]int{}
		died := 0
		for i := 0; i < runs; i++ {
			cmd := exec.Command(os.Args[0], "-test.run=^TestChild$", "-test.v")
			cmd.Env = append(os.Environ(), "SENDWEAK_KIND="+kind)
			out, _ := cmd.CombinedOutput()
			end, first := "no result", true
			for _, ln := range strings.Split(string(out), "\n") {
				if strings.HasPrefix(ln, "panic: ") || strings.HasPrefix(ln, "fatal error: ") {
					if first {
						end, first = ln, false
						died++
						if ends[end] == 0 {
							t.Logf("%s: first such output:\n%s", kind, head(string(out), ln))
						}
					}
				} else if strings.HasPrefix(ln, "RESULT ") && first {
					end = ln
				}
			}
			if strings.Contains(string(out), "WARNING: DATA RACE") {
				end = "[race reported] " + end
			}
			ends[end]++
		}
		t.Logf("%s: %d of %d servers died", kind, died, runs)
		for e, n := range ends {
			t.Logf("  %d x %s", n, e)
		}
		if kind == "none" && died != 0 || kind == "whole" && died == 0 {
			t.Errorf("%s: %d servers died", kind, died)
		}
	}
}

// head is the 24 lines of out from the line ln on.
func head(out, ln string) string {
	ls := strings.Split(out[strings.Index(out, ln):], "\n")
	return strings.Join(ls[:min(24, len(ls))], "\n")
}
