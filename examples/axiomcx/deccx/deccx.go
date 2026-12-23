// Package deccx: a counterexample to the claim that grpc's dec yields the call's request on every
// successful call. The handler retries dec after a failure; under MaxRecvMsgSize(10) a later call
// decodes the unread bytes of the refused request as another message.
package deccx

import (
	"context"

	"google.golang.org/grpc"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// Msg is the one request the client ever sends.
const Msg = "xxx\x00\x00\x00\x00\x05\x0a\x03bad"

func try(dec func(any) error) error {
	in := new(wrapperspb.StringValue)
	err := dec(in)
	if err == nil {
		if in.Value != Msg {
			panic("dec returned a message the client never sent")
		}
	}
	return err
}

// Handler is a grpc.MethodDesc.Handler.
func Handler(srv any, ctx context.Context, dec func(any) error, ic grpc.UnaryServerInterceptor) (any, error) {
	err := try(dec)
	if err != nil {
		err = try(dec)
	}
	if err != nil {
		err = try(dec)
	}
	if err != nil {
		return nil, err
	}
	return wrapperspb.String("ok"), nil
}
