# Proof: mixing can leave the buyer better off than every pure equilibrium

One buyer, one good. The value is 1, 2 or 3 with probabilities 1/3, 1/6, 1/2. The buyer sends a true set (one that contains the value), the seller then names a price.

**The mixed equilibrium.**
- Value 1 says {1,3}. Value 2 says {2,3}. Value 3 says {2,3} with probability 2/3 and {1,3} with probability 1/3.
- After {2,3} the weights of values 2 and 3 are 1/6 and 1/3. The prices 2 and 3 earn the same (2 · 1/2 = 3 · 1/3), and the seller names 2.
- After {1,3} the weights of values 1 and 3 are 1/3 and 1/6. The prices 1 and 3 earn the same (1 · 1/2 = 3 · 1/6), and the seller names each with probability 1/2.
- After any other set the seller believes in the highest value in it and names that value as the price.

A buyer of value 3 gets 3 − 2 = 1 after {2,3} and ½ · 2 = 1 after {1,3}, and 0 after any other true set. So the buyer is indifferent between the two and may mix. Values 1 and 2 get 0 whatever they say. The ex ante utility is 1/2 · 1 = 1/2.

**Every equilibrium with pure messages gives at most 1/6.** No price below 1 is best, since 1 sells always. So value 1 gets 0 and value 2 at most 1. Let M be the message of value 3. In M the weight of value 3 is 1/2, that of value 2 at most 1/6, that of value 1 at most 1/3. The price 3 earns 3/2. A price of at most 1 earns at most 1; a price in (1,2] at most 2 · 2/3 = 4/3; a price in (2,3) less than 3/2. So after M no price below 3 is named, and value 3 gets 0. In all: at most 1/6 · 1. This holds however the seller mixes.

**1/6 is reached.** Values 1 and 2 say {1,2}, value 3 says {3}: the prices are 1 and 3. ∎

**Why mixing helps.** In a pure equilibrium the mass of value 3 stays in one message and is too large for any low price. With mixing it is shared between two low values. What makes value 3 willing to be shared is the seller's draw between two equally good prices: it makes the two messages worth the same. If the seller named one price for sure after every message, two messages used by a type that gains would bear the same price and could be joined to one, so mixing would add nothing.
