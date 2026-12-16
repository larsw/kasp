% Maximum flow with whole-number flows. The flow into every node except the source and the sink
% equals the flow out of it, and an arc carries at most its capacity.
% Input: arc(From,To,Capacity), source(S) and sink(T).
node(U) :- arc(U,_,_).
node(V) :- arc(_,V,_).
amount(0..C) :- arc(_,_,C).
1 { flow(U,V,F) : amount(F), F <= C } 1 :- arc(U,V,C).
:- node(N), not source(N), not sink(N),
   In = #sum { F,U : flow(U,N,F) }, Out = #sum { F,V : flow(N,V,F) }, In != Out.
#maximize { F,U : flow(U,T,F), sink(T) }.
#show flow/3.
