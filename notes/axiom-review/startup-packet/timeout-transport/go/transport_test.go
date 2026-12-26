package axtransport

// transport.NewTimeoutTransport with no certificate (TLSInfo.Empty): which errors there are, and that a program can read them.

import (
	"encoding/pem"
	"errors"
	"fmt"
	"io/fs"
	"math/rand"
	"net"
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"testing"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/transport"
	"go.uber.org/zap"
)

func try(info transport.TLSInfo) error {
	if !info.Empty() {
		panic("not Empty")
	}
	tr, err := transport.NewTimeoutTransport(info, time.Second, 0, 0)
	if (tr == nil) != (err != nil) {
		panic("both or neither")
	}
	return err
}

// readable: what errReadable says. Error() returns; no type of the chain has Format or Errors() []error; the walk ends.
func readable(t *testing.T, err error, seen map[string]string) {
	if err.Error() == "" {
		t.Fatal("empty")
	}
	name := ""
	for e, n := err, 0; e != nil; n++ {
		if n > 20 {
			t.Fatal("the chain does not end")
		}
		ty := reflect.TypeOf(e)
		for _, m := range []string{"Format", "Errors", "As"} {
			if _, ok := ty.MethodByName(m); ok {
				t.Fatalf("%v has %s", ty, m)
			}
		}
		if _, ok := e.(interface{ Unwrap() []error }); ok {
			t.Fatalf("%v unwraps to many", ty)
		}
		name += " > " + ty.String()
		e = errors.Unwrap(e)
	}
	var pe *fs.PathError
	var ae *net.AddrError
	errors.As(err, &pe)
	errors.As(err, &ae)
	seen[name] = err.Error()
}

func TestErrors(t *testing.T) {
	d := t.TempDir()
	seen := map[string]string{}
	bad := func(info transport.TLSInfo) {
		if err := try(info); err == nil {
			t.Fatalf("no error: %+v", info)
		} else {
			readable(t, err, seen)
		}
	}
	bad(transport.TLSInfo{TrustedCAFile: filepath.Join(d, "none")})
	bad(transport.TLSInfo{TrustedCAFile: d})
	bad(transport.TLSInfo{EmptyCN: true})
	for _, a := range []string{"1:2:3", "[::1", "no-such-host.invalid", "256.256.256.256", "bad host", "::1%nozone"} {
		bad(transport.TLSInfo{LocalAddr: a})
	}
	// certificates with bytes changed
	info, err := transport.SelfCert(zap.NewNop(), d, []string{"localhost"}, 1)
	if err != nil {
		t.Fatal(err)
	}
	b, _ := os.ReadFile(info.CertFile)
	der, _ := pem.Decode(b)
	ca := filepath.Join(d, "ca")
	r := rand.New(rand.NewSource(1))
	fails := 0
	for i := 0; i < 20000; i++ {
		x := append([]byte{}, der.Bytes...)
		if i%5 == 0 {
			x = x[:r.Intn(len(x))]
		}
		for j := 0; j < 1+r.Intn(3) && len(x) > 0; j++ {
			x[r.Intn(len(x))] = byte(r.Intn(256))
		}
		os.WriteFile(ca, pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: x}), 0o600)
		if err := try(transport.TLSInfo{TrustedCAFile: ca}); err != nil {
			fails++
			readable(t, err, seen)
		}
	}
	var ks []string
	for k := range seen {
		ks = append(ks, k)
	}
	sort.Strings(ks)
	fmt.Println("certificates refused:", fails)
	for _, k := range ks {
		fmt.Printf("%s   e.g. %q\n", k, seen[k])
	}
	// the member's own TLSInfo
	if err := try(transport.TLSInfo{}); err != nil {
		t.Fatal(err)
	}
}

func panics(t *testing.T, f func()) {
	defer func() {
		p := recover()
		if p == nil {
			t.Fatal("no panic: the variant is not refuted")
		}
		fmt.Printf("%s: panic: %v\n", t.Name(), p)
	}()
	f()
}

func TestV1NoError(t *testing.T) {
	panics(t, func() {
		if err := try(transport.TLSInfo{TrustedCAFile: "/none"}); err != nil {
			panic("claim: no error with no certificate: " + err.Error())
		}
	})
}

func TestV2PathError(t *testing.T) {
	panics(t, func() {
		_ = try(transport.TLSInfo{LocalAddr: "1:2:3"}).(*fs.PathError)
	})
}

func TestV3AnyTLSInfo(t *testing.T) {
	info, err := transport.SelfCert(zap.NewNop(), t.TempDir(), []string{"localhost"}, 1)
	if err != nil {
		t.Fatal(err)
	}
	panics(t, func() {
		transport.NewTimeoutTransport(transport.TLSInfo{CertFile: info.CertFile, KeyFile: info.KeyFile, AllowedCN: "x", Logger: &zap.Logger{}}, 0, 0, 0)
	})
}

func TestV4TransportOnError(t *testing.T) {
	panics(t, func() {
		tr, _ := transport.NewTimeoutTransport(transport.TLSInfo{TrustedCAFile: "/none"}, 0, 0, 0)
		tr.CloseIdleConnections()
	})
}
