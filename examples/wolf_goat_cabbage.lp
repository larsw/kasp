% The farmer must ferry a wolf, a goat and a cabbage across a river. The boat holds the farmer
% and one passenger, the wolf eats the goat and the goat eats the cabbage when left alone.
% Each step the farmer crosses, with at most one passenger from his own bank. The constant t is
% the number of crossings; the answer sets are the plans with exactly t crossings.
#const t = 7.
time(0..t).
thing(wolf). thing(goat). thing(cabbage).
other(left,right). other(right,left).
eats(wolf,goat). eats(goat,cabbage).
at(farmer,left,0).
at(X,left,0) :- thing(X).
{ carry(X,T) : thing(X) } 1 :- time(T), T < t.
:- carry(X,T), at(X,S,T), not at(farmer,S,T).
at(farmer,S2,T+1) :- at(farmer,S,T), other(S,S2), T < t.
at(X,S2,T+1) :- carry(X,T), at(farmer,S,T), other(S,S2).
at(X,S,T+1) :- thing(X), at(X,S,T), not carry(X,T), T < t.
:- eats(X,Y), at(X,S,T), at(Y,S,T), not at(farmer,S,T).
:- thing(X), not at(X,right,t).
:- not at(farmer,right,t).
#show carry/2.
