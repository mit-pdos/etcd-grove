package lc

import (
	"context"
	"net"
	"testing"
	"time"
)

func TestLC(t *testing.T) {
	cc, cancel := context.WithCancel(context.Background())
	cancel()
	ctxs := map[string]context.Context{"nil": nil, "bg": context.Background(), "cancelled": cc}
	cfgs := map[string]*net.ListenConfig{"zero": {}, "ka-1": {KeepAlive: -1}, "ka": {KeepAlive: time.Hour},
		"kac": {KeepAliveConfig: net.KeepAliveConfig{Enable: true, Idle: -5, Interval: 1 << 62, Count: -9}},
		"kac0": {KeepAliveConfig: net.KeepAliveConfig{Enable: true, Count: 1 << 40}}}
	m1, m0 := &net.ListenConfig{}, &net.ListenConfig{}
	m1.SetMultipathTCP(true)
	m0.SetMultipathTCP(false)
	cfgs["mptcp"], cfgs["nomptcp"] = m1, m0
	for cn, ctx := range ctxs {
		for n, lc := range cfgs {
			for _, nw := range []string{"tcp", "tcp4"} {
				for _, a := range []string{"127.0.0.1:0", ":0", "0.0.0.0:0"} {
					l, err := lc.Listen(ctx, nw, a)
					if err != nil {
						t.Fatalf("%s %s %s %s: %v", cn, n, nw, a, err)
					}
					if _, ok := l.(*net.TCPListener); !ok {
						t.Fatalf("%T", l)
					}
					port := l.Addr().(*net.TCPAddr).Port
					ad := (&net.TCPAddr{IP: net.IPv4(127, 0, 0, 1), Port: port}).String()
					_, err = lc.Listen(ctx, nw, ad)
					if oe, ok := err.(*net.OpError); !ok || oe.Op != "listen" || oe.Net != nw || oe.Source != nil {
						t.Fatalf("in use: %#v", err)
					}
					d, err := net.Dial("tcp4", ad)
					if err != nil {
						t.Fatal(err)
					}
					s, err := l.Accept()
					if err != nil {
						t.Fatal(err)
					}
					d.Write([]byte("hi"))
					b := make([]byte, 2)
					if _, err := s.Read(b); err != nil || string(b) != "hi" {
						t.Fatal(err)
					}
					d.Close()
					s.Close()
					l.Close()
				}
			}
		}
	}
}
