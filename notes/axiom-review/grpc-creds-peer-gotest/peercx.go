// Package peercx: a program the axioms grpc.ClientConn.Invoke (grpcInvokerOk's post, grpcPeerBuf /
// grpcWrotePeer) and grpc.WithTransportCredentials (descriptor .transportCreds, any credentials)
// cover, whose written peer is not what grpcWrotePeer claims.
package peercx

import (
	"context"
	"net"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials"
	healthpb "google.golang.org/grpc/health/grpc_health_v1"
	"google.golang.org/grpc/health"
	"google.golang.org/grpc/peer"
)

// myInfo: the AuthInfo our credentials' handshake returns.
type myInfo struct{}

func (myInfo) AuthType() string { return "mine" }

// panicInfo: an AuthInfo whose AuthType panics (variant B: Peer.String's proved spec says it returns).
type panicInfo struct{}

func (panicInfo) AuthType() string { panic("AuthType") }

// myCreds: transport credentials that do no security, like insecure's, but report their own AuthInfo.
// Info().SecurityProtocol is "insecure", so the model (models/grpc dialAddr) accepts them too.
type myCreds struct{ info credentials.AuthInfo }

func (c myCreds) ClientHandshake(_ context.Context, _ string, conn net.Conn) (net.Conn, credentials.AuthInfo, error) {
	return conn, c.info, nil
}
func (c myCreds) ServerHandshake(conn net.Conn) (net.Conn, credentials.AuthInfo, error) {
	return conn, c.info, nil
}
func (c myCreds) Info() credentials.ProtocolInfo {
	return credentials.ProtocolInfo{SecurityProtocol: "insecure"}
}
func (c myCreds) Clone() credentials.TransportCredentials { return c }
func (c myCreds) OverrideServerName(string) error         { return nil }

func serve(addr string) {
	lis, err := net.Listen("tcp", addr)
	if err != nil {
		panic(err)
	}
	s := grpc.NewServer()
	healthpb.RegisterHealthServer(s, health.NewServer())
	go s.Serve(lis)
}

func call(addr string, info credentials.AuthInfo) *peer.Peer {
	conn, err := grpc.NewClient("passthrough:///"+addr, grpc.WithTransportCredentials(myCreds{info}))
	if err != nil {
		return nil
	}
	var p peer.Peer
	req, rep := &healthpb.HealthCheckRequest{}, &healthpb.HealthCheckResponse{}
	if err := conn.Invoke(context.Background(), "/grpc.health.v1.Health/Check", req, rep, grpc.Peer(&p)); err != nil {
		return nil // the proof's error branch: nothing checked
	}
	return &p
}

// MainA: grpcWrotePeer says AuthInfo is nil or insecure's info; a type assertion to myInfo cannot succeed.
func MainA() {
	serve("127.0.0.1:7391")
	p := call("127.0.0.1:7391", myInfo{})
	if p == nil {
		return
	}
	if _, ok := p.AuthInfo.(myInfo); ok {
		panic("grpcWrotePeer: AuthInfo is myInfo")
	}
}

// MainB: Peer.String's spec (proved from grpcPeerBuf) says it returns; AuthType panics.
func MainB() {
	serve("127.0.0.1:7392")
	p := call("127.0.0.1:7392", panicInfo{})
	if p == nil {
		return
	}
	_ = p.String()
}
