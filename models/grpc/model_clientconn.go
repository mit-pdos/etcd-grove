/*
 *
 * Copyright 2026 the etcd-grove authors.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 */

package grpc

// MODEL: the ClientConn's connection management, in place of grpc-go's resolver wrapper
// (resolver_wrapper.go), balancer wrapper and balancers (balancer_wrapper.go, balancer/...),
// picker (picker_wrapper.go), subchannels and their transports (addrConn, clientconn.go) and
// idleness manager (internal/idle).
//
// The resolver is the program's (the builder of the target's scheme, as grpc-go chooses it), built
// when the ClientConn leaves idleness (at its first RPC, at Connect, at DialContext) and closed
// when it enters idleness or closes; the resolver wrapper (resolver.ClientConn) records every
// address the resolver reports, in Addresses or Endpoints, since it was built, and connects to
// each new one at once, with no RPC (eagerDial, as grpc-go's balancer does). An attempt (a
// csAttempt's getTransport) waits until there is one, picks any (modelChooseN: grpc-go's
// round_robin picks among the READY subchannels of the latest update, and a subchannel of an
// address since removed may still serve a pick), dials it through the dial options' dialer (else a
// net.Dialer), runs the transport credentials' client handshake, and gets a fresh connection of
// its own: one stream per connection (model_transport.go). A fail-fast attempt (WaitForReady
// false) fails with Unavailable when the dial fails, when the resolver reported an error and no
// address, or at the model's choice (a fail-fast RPC fails whenever grpc-go's picker is in
// TRANSIENT_FAILURE); a wait-for-ready attempt waits and dials again (with the dial options'
// backoff) until its context is done.
//
// Idleness: after the last active RPC ends, the ClientConn may enter idleness (the model's choice:
// grpc-go's idleness manager does after the idle timeout, 30 minutes by default), closing the
// resolver; the next RPC (or Connect) builds it again, as grpc-go's ExitIdleMode does. So the
// resolver's Build and Close interleave with RPCs as in grpc-go
// (issues/etcd-client-resolver-build-race.md stays reachable).

import (
	"context"
	"errors"
	internalbackoff "google.golang.org/grpc/internal/backoff"
	"net"
	"strings"
	"sync"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/connectivity"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/internal/transport/networktype"
	"google.golang.org/grpc/resolver"
	"google.golang.org/grpc/serviceconfig"
	"google.golang.org/grpc/status"
)

// ccResolverWrapper is the resolver.ClientConn the ClientConn gives its resolver: what the
// resolver reported since it was built.
type ccResolverWrapper struct {
	cc       *ClientConn
	resolver resolver.Resolver // set once built (under cc.idleMu)

	mu     sync.Mutex
	closed bool
	addrs  []resolver.Address // every address reported since the build; nil until a state is reported
	err    error              // the resolver's error, while it reported no address
	notify chan struct{}      // closed and replaced at each update
}

func newCCResolverWrapper(cc *ClientConn) *ccResolverWrapper {
	return &ccResolverWrapper{cc: cc, notify: make(chan struct{})}
}

// update records an update's addresses (or the resolver's error) and wakes the waiting attempts.
// addrs is nil for an error (ReportError, a failed Build) and not nil for a state, even an empty
// one: grpc-go builds its balancer at the first state, and what an RPC is told of a resolver's
// error depends on whether there is one (getTransportConn).
func (ccr *ccResolverWrapper) update(addrs []resolver.Address, err error) {
	ccr.mu.Lock()
	defer ccr.mu.Unlock()
	if ccr.closed {
		return
	}
	for _, a := range addrs {
		known := false
		for _, b := range ccr.addrs {
			if a.Equal(b) {
				known = true
			}
		}
		if !known {
			ccr.addrs = append(ccr.addrs, a)
			go ccr.eagerDial(a)
		}
	}
	if ccr.addrs == nil && addrs != nil {
		ccr.addrs = []resolver.Address{}
	}
	if len(ccr.addrs) == 0 {
		ccr.err = err
	} else {
		ccr.err = nil
	}
	close(ccr.notify)
	ccr.notify = make(chan struct{})
}

// eagerDial is the connection grpc-go's balancer makes to a newly reported address without any RPC
// (MODEL: since 2026-12-04, #81's F1; until then the model dialed only for an RPC's attempt, so a
// DialContext, or an RPC that failed before its pick, made no connection, where grpc-go writes its
// preface). grpc-go v1.84.0: a resolver update (resolver_wrapper.go:129-143, UpdateState, and
// clientconn.go:807-870, updateResolverStateAndUnlock) goes to the balancer
// (balancer_wrapper.go:111, updateClientConnState): round_robin's endpointsharding builds a
// pick_first child per endpoint (balancer/roundrobin/roundrobin.go:50-53,
// balancer/endpointsharding/endpointsharding.go:137-145), and pick_first, the default policy too,
// connects a SubConn for its first address at once (balancer/pickfirst/pickfirst.go:210-335,
// UpdateClientConnState, startFirstPassLocked at :370-378, requestConnectionLocked at :508-535:
// sd.subConn.Connect()), which dials and writes the client preface with no RPC
// (clientconn.go:981-1000 connect, :1325 resetTransportAndUnlock, :1489 createTransport;
// internal/transport/http2_client.go:431, t.conn.Write(clientPreface)). DialContext gets there
// at once (clientconn.go:278-306: exitIdleMode, which starts the resolver). The model: one
// connection attempt per newly reported address (dialAddr: the dial, the insecure handshake, the
// client preface out and the server's SETTINGS in, as an attempt's), whose connection, if made,
// is closed: the model's RPCs keep their own connections (one stream per connection), so this
// connection only shows the network what grpc-go's subchannel shows it, a preface and nothing
// else, held open (closing it later is a matter of timing: the goroutine may be scheduled
// arbitrarily late) or closed. Then, at the model's choice, it dials again (grpc-go's subchannel
// reconnects with backoff after a failure, and pick_first reconnects an idle SubConn; delays are
// not modelled), unless the wrapper is closed (grpc-go shuts its subchannels down when the
// ClientConn enters idleness or closes). Over-approximations: every reported address is dialed
// (pick_first dials its next address only after a failure), and the dial may fail, so an address
// may also see no connection. In Go the common side: one attempt.
func (ccr *ccResolverWrapper) eagerDial(addr resolver.Address) {
	for {
		conn, _, err := ccr.cc.dialAddr(addr)
		if err == nil {
			conn.Close()
		}
		if !modelChoose() {
			return
		}
		ccr.mu.Lock()
		closed := ccr.closed
		ccr.mu.Unlock()
		if closed {
			return
		}
	}
}

// UpdateState is resolver.ClientConn.UpdateState: the state's addresses, in Addresses and in
// Endpoints, are recorded. A service config is checked to be the model's (parseServiceConfig's
// result); it changes nothing.
func (ccr *ccResolverWrapper) UpdateState(s resolver.State) error {
	if s.ServiceConfig != nil {
		if s.ServiceConfig.Err != nil {
			stuck() // MODEL: not modelled (stuck): grpc: a resolver's service config error
		}
		if _, ok := s.ServiceConfig.Config.(*ServiceConfig); !ok {
			stuck() // MODEL: not modelled (stuck): grpc: a service config not parsed by the ClientConn
		}
	}
	addrs := append([]resolver.Address{}, s.Addresses...) // not nil: a state (update)
	for _, ep := range s.Endpoints {
		addrs = append(addrs, ep.Addresses...)
	}
	var err error
	if len(addrs) == 0 {
		// pick_first's response to a state without addresses (UpdateClientConnState). MODEL: with
		// round_robin grpc-go's text is "no children to pick from", of this and of a later
		// ReportError's or failed Build's error.
		err = errors.New("produced zero addresses")
	}
	ccr.update(addrs, err)
	return nil
}

// ReportError is resolver.ClientConn.ReportError.
func (ccr *ccResolverWrapper) ReportError(err error) {
	ccr.update(nil, err)
}

// NewAddress is resolver.ClientConn.NewAddress.
func (ccr *ccResolverWrapper) NewAddress(addrs []resolver.Address) {
	if addrs == nil {
		addrs = []resolver.Address{} // a state (update)
	}
	ccr.update(addrs, errors.New("produced zero addresses"))
}

// ParseServiceConfig is resolver.ClientConn.ParseServiceConfig.
func (ccr *ccResolverWrapper) ParseServiceConfig(scJSON string) *serviceconfig.ParseResult {
	return parseServiceConfig(scJSON, ccr.cc.dopts.maxCallAttempts)
}

// resolveNow asks the resolver to resolve again (ccResolverWrapper.resolveNow), as grpc-go does
// when a connection attempt fails.
func (ccr *ccResolverWrapper) resolveNow() {
	ccr.cc.idleMu.Lock()
	r := ccr.resolver
	ccr.mu.Lock()
	closed := ccr.closed
	ccr.mu.Unlock()
	if r != nil && !closed {
		r.ResolveNow(resolver.ResolveNowOptions{})
	}
	ccr.cc.idleMu.Unlock()
}

// exitIdleMode builds the resolver if the ClientConn is idle (ClientConn.exitIdleMode, with the
// resolver wrapper's start). The resolver's Build may call the wrapper back.
func (cc *ClientConn) exitIdleMode() error {
	cc.idleMu.Lock()
	defer cc.idleMu.Unlock()
	cc.mu.Lock()
	if cc.streams == nil {
		cc.mu.Unlock()
		return errConnClosing
	}
	if !cc.idle {
		cc.mu.Unlock()
		return nil
	}
	cc.idle = false
	ccr := newCCResolverWrapper(cc)
	cc.resolverWrapper = ccr
	cc.mu.Unlock()

	// Set state to CONNECTING before building the name resolver
	// so the channel does not remain in IDLE.
	cc.csMgr.updateState(connectivity.Connecting)

	opts := resolver.BuildOptions{
		DisableServiceConfig: cc.dopts.disableServiceConfig,
		DialCreds:            cc.dopts.copts.TransportCredentials,
		CredsBundle:          cc.dopts.copts.CredsBundle,
		Dialer:               cc.dopts.copts.Dialer,
		Authority:            cc.authority,
	}
	r, err := cc.resolverBuilder.Build(cc.parsedTarget, ccr, opts)
	if err != nil {
		// As grpc-go: an error reported by the resolver before any valid update.
		cc.csMgr.updateState(connectivity.TransientFailure)
		ccr.update(nil, err)
		return errors.New("failed to start resolver: " + err.Error())
	}
	ccr.resolver = r
	return nil
}

// enterIdleMode closes the resolver (ClientConn.enterIdleMode); the next RPC builds a new one.
func (cc *ClientConn) enterIdleMode() {
	cc.idleMu.Lock()
	defer cc.idleMu.Unlock()
	cc.mu.Lock()
	if cc.streams == nil || cc.idle || cc.activeCalls != 0 {
		cc.mu.Unlock()
		return
	}
	cc.idle = true
	ccr := cc.resolverWrapper
	cc.resolverWrapper = nil
	cc.mu.Unlock()
	cc.csMgr.updateState(connectivity.Idle)
	ccr.close()
}

// close closes the resolver (ccResolverWrapper.close); called under cc.idleMu.
func (ccr *ccResolverWrapper) close() {
	if ccr == nil {
		return
	}
	ccr.mu.Lock()
	ccr.closed = true
	close(ccr.notify)
	ccr.notify = make(chan struct{})
	ccr.mu.Unlock()
	if ccr.resolver != nil {
		ccr.resolver.Close()
		ccr.resolver = nil
	}
}

// onCallBegin tracks an RPC's start (idle.Manager.OnCallBegin): the ClientConn leaves idleness.
func (cc *ClientConn) onCallBegin() error {
	cc.mu.Lock()
	if cc.streams == nil {
		cc.mu.Unlock()
		return ErrClientConnClosing
	}
	cc.activeCalls++
	cc.mu.Unlock()
	if err := cc.exitIdleMode(); err != nil && err == errConnClosing {
		return ErrClientConnClosing
	}
	return nil
}

// onCallEnd tracks an RPC's end (idle.Manager.OnCallEnd): when none is left, the ClientConn may
// enter idleness (the model's choice).
func (cc *ClientConn) onCallEnd() {
	cc.mu.Lock()
	cc.activeCalls--
	quiet := cc.activeCalls == 0
	cc.mu.Unlock()
	if quiet && modelChoose() {
		cc.enterIdleMode()
	}
}

// addStream registers an attempt's stream, whose connection Close closes; false if the
// ClientConn is closed.
func (cc *ClientConn) addStream(s *clientTransportStream) bool {
	cc.mu.Lock()
	defer cc.mu.Unlock()
	if cc.streams == nil {
		return false
	}
	cc.streams[s] = struct{}{}
	return true
}

func (cc *ClientConn) removeStream(s *clientTransportStream) {
	cc.mu.Lock()
	if cc.streams != nil {
		delete(cc.streams, s)
	}
	cc.mu.Unlock()
}

// getTransportConn is an attempt's pick and connection (pickerWrapper.pick, with the subchannel's
// connection attempt, addrConn.createTransport and NewHTTP2Client's dial and handshake).
func (cc *ClientConn) getTransportConn(ctx context.Context, failFast bool) (net.Conn, credentials.AuthInfo, error) {
	retries := 0
	for {
		cc.mu.Lock()
		closed := cc.streams == nil
		ccr := cc.resolverWrapper
		cc.mu.Unlock()
		if closed {
			return nil, nil, ErrClientConnClosing
		}
		if ccr == nil {
			// Idle (entered between this RPC's start and now, impossible while it is active).
			if err := cc.exitIdleMode(); err == errConnClosing {
				return nil, nil, ErrClientConnClosing
			}
			continue
		}
		ccr.mu.Lock()
		addrs := ccr.addrs
		rerr := ccr.err
		notify := ccr.notify
		rclosed := ccr.closed
		ccr.mu.Unlock()
		if rclosed {
			continue
		}
		if len(addrs) == 0 {
			if rerr != nil && addrs != nil {
				// The balancer's picker: the resolver's error as its text (pickfirst.go:206).
				rerr = errors.New("name resolver error: " + rerr.Error())
			}
			if rerr != nil {
				// pickerWrapper.pick, of a picker that fails with rerr. With no balancer yet (a failed
				// Build, or ReportError before any state) the picker's error is the resolver's own, with
				// no prefix (gracefulswitch.Balancer.ResolverError: base.NewErrPicker(err)).
				if st, ok := status.FromError(rerr); ok {
					// Status error: end the RPC unconditionally with this status.
					// Restrict the code to the list allowed by gRFC A54
					// (istatus.IsRestrictedControlPlaneCode, inline).
					switch st.Code() {
					case codes.InvalidArgument, codes.NotFound, codes.AlreadyExists, codes.FailedPrecondition,
						codes.Aborted, codes.OutOfRange, codes.DataLoss:
						rerr = status.Errorf(codes.Internal, "received picker error with illegal status: %v", rerr)
					}
					return nil, nil, rerr
				}
				if failFast {
					return nil, nil, status.Error(codes.Unavailable, rerr.Error())
				}
			}
			select {
			case <-notify:
				continue
			case <-ctx.Done():
				err := status.FromContextError(ctx.Err()).Err()
				if rerr != nil {
					err = status.Error(status.Code(err), "latest balancer error: "+rerr.Error())
				}
				return nil, nil, err
			case <-cc.ctx.Done():
				return nil, nil, ErrClientConnClosing
			}
		}
		if failFast && modelChoose() {
			// grpc-go's picker in TRANSIENT_FAILURE (every subchannel's last attempt failed).
			return nil, nil, status.Error(codes.Unavailable, "connection error: desc = \"transport: Error while dialing\"")
		}
		addr := addrs[modelChooseAddr(&cc.picks, addrs)]
		// The connection attempt is the subchannel's, not the RPC's: the RPC stops waiting for it
		// when its context is done (the connection, if made, is then closed: no later RPC is
		// sent on it, as none of this attempt's was).
		ch := make(chan dialResult, 1)
		go func() {
			done := modelNoteDial(&cc.picks, addr.Addr)
			conn, authInfo, err := cc.dialAddr(addr)
			done(err == nil)
			ch <- dialResult{conn, authInfo, err}
		}()
		var r dialResult
		select {
		case r = <-ch:
		case <-ctx.Done():
			go abandonDial(ch)
			return nil, nil, status.FromContextError(ctx.Err()).Err()
		case <-cc.ctx.Done():
			go abandonDial(ch)
			return nil, nil, ErrClientConnClosing
		}
		conn, authInfo, err := r.conn, r.authInfo, r.err
		if err == nil {
			cc.csMgr.updateState(connectivity.Ready)
			return conn, authInfo, nil
		}
		cc.updateConnectionError(err)
		cc.csMgr.updateState(connectivity.TransientFailure)
		ccr.resolveNow()
		if failFast {
			return nil, nil, status.Error(codes.Unavailable, err.Error())
		}
		t := time.NewTimer(internalbackoff.DefaultExponential.Backoff(retries)) // MODEL: dialOptions has no bs
		retries++
		select {
		case <-t.C:
		case <-ctx.Done():
			t.Stop()
			return nil, nil, status.FromContextError(ctx.Err()).Err()
		case <-cc.ctx.Done():
			t.Stop()
			return nil, nil, ErrClientConnClosing
		}
	}
}

// dialResult is a connection attempt's outcome.
type dialResult struct {
	conn     net.Conn
	authInfo credentials.AuthInfo
	err      error
}

// abandonDial closes the connection of an attempt nobody waits for any more.
func abandonDial(ch chan dialResult) {
	if r := <-ch; r.conn != nil {
		r.conn.Close()
	}
}

// dialAddr connects to addr (transport's dial and NewHTTP2Client's handshake): through the dial
// options' dialer, else a net.Dialer; then the transport credentials' client handshake, which the
// model supports only for insecure credentials; then the client's preface out and the server's
// in (HTTP/2's SETTINGS: grpc-go uses a connection only once the server's preface arrived, within
// the connect deadline), so that no stream is ever written on a connection the server has not
// accepted as gRPC.
func (cc *ClientConn) dialAddr(addr resolver.Address) (net.Conn, credentials.AuthInfo, error) {
	connectCtx, cancel := context.WithTimeout(cc.ctx, minConnectTimeout)
	defer cancel()
	address := addr.Addr
	networkType, ok := networktype.Get(addr)
	var conn net.Conn
	var err error
	if fn := cc.dopts.copts.Dialer; fn != nil {
		if networkType == "unix" && !strings.HasPrefix(address, "\x00") {
			stuck() // MODEL: not modelled (stuck): grpc: a unix address with a custom dialer
		}
		conn, err = fn(connectCtx, address)
	} else {
		if !ok {
			networkType = "tcp"
		}
		// MODEL: net.DialTimeout(networkType, address, minConnectTimeout), since 2026-12-03 (C-F3:
		// DialTimeout has the net extension's spec, DialContext none), for grpc-go v1.84.0's
		// internal/transport/http2_client.go:182-188 (dial): ParseDialTarget(address) when the address
		// has no network type, a proxy dial when it carries proxy attributes, else
		// internal.NetDialerWithTCPKeepalive().DialContext(connectCtx, networkType, address).
		// What differs:
		//  - Close: grpc-go's connectCtx is under cc.ctx, so ClientConn.Close cancels a dial in flight
		//    (it fails at once, "operation was canceled"); the model's dial is not stopped by Close
		//    and goes on to its end (or minConnectTimeout), and nothing waits for it after Close:
		//    getTransportConn returns ErrClientConnClosing on cc.ctx.Done() (its select, loop head and
		//    timer select) and hands the dial's channel to abandonDial, which closes a connection that
		//    completes late; if its select takes the dial's result instead, addStream fails and the RPC
		//    gets ErrClientConnClosing. The model so loses one outcome it had with DialContext, a
		//    fail-fast RPC failing with Unavailable "...operation was canceled" when the dial's result
		//    and cc.ctx.Done() are ready together, which grpc-go reports to no RPC (its addrConn is
		//    torn down before its context is canceled, so the dial's error moves no picker). The
		//    server may see a connection that closes after the preface with no stream, as with
		//    grpc-go when the connect completes before the cancellation: timing only.
		//  - The deadline and timeout are the same: connectCtx's deadline is minConnectTimeout from
		//    now (DialTimeout's starts microseconds later; dl below is still connectCtx's), and a
		//    timeout is "i/o timeout" either way (net maps the context's DeadlineExceeded to
		//    errTimeout); dialing an address list (partialDeadline) is net's in both.
		//  - Keepalive: grpc-go's dialer sets SO_KEEPALIVE with the OS's parameters (KeepAlive: -1,
		//    internal/tcp_keepalive_unix.go); the model's does not. Keepalive only cuts a dead
		//    connection, which the net extension lets the network do at any time.
		//  - No ParseDialTarget and no proxy: the model dials "tcp" (the address's network type if it
		//    has one) where grpc-go dials a Unix socket for "unix:path" / "unix://path". Known gap,
		//    excluded on the proved paths: an address grpc's dial admits carries no attributes
		//    (grpcAddrIn: no network type, no proxy attributes) and net.DialTimeout's spec takes
		//    network "tcp"/"tcp4" (tcpNet) and a numeric IPv4 host:port (addrOk), on which
		//    ParseDialTarget returns ("tcp", address) unchanged. etcd's client, which makes a
		//    "unix:" address of a unix(s):// endpoint, gets only plain endpoints (plainEndpoint,
		//    endpoint.Interpret.spec's premise).
		conn, err = net.DialTimeout(networkType, address, minConnectTimeout)
	}
	if err != nil {
		return nil, nil, connectionError{Desc: "transport: Error while dialing: " + err.Error()}
	}
	creds := cc.dopts.copts.TransportCredentials
	if creds == nil && cc.dopts.copts.CredsBundle != nil {
		creds = cc.dopts.copts.CredsBundle.TransportCredentials()
	}
	if creds.Info().SecurityProtocol != "insecure" {
		stuck() // MODEL: not modelled (stuck): grpc: transport credentials other than insecure
	}
	addr.ServerName = cc.getServerName(addr)
	conn, authInfo, err := creds.ClientHandshake(connectCtx, addr.ServerName, conn)
	if err != nil {
		conn.Close()
		return nil, nil, connectionError{Desc: "transport: authentication handshake failed: " + err.Error()}
	}
	if _, err := conn.Write([]byte(clientPreface)); err != nil {
		conn.Close()
		return nil, nil, connectionError{Desc: "transport: failed to write client preface: " + err.Error()}
	}
	dl, _ := connectCtx.Deadline()
	conn.SetReadDeadline(dl)
	kind, err := readFrameKind(conn)
	if err == nil && kind != frameSettings {
		err = errMalformedFrame
	}
	if err != nil {
		conn.Close()
		return nil, nil, connectionError{Desc: "error reading server preface: " + err.Error()}
	}
	conn.SetReadDeadline(time.Time{})
	return conn, authInfo, nil
}
